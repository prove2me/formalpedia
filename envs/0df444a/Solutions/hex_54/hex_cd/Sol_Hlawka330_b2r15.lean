-- Prove2me | solution 1 for Hlawka330.b2r15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:24:05.18777+00:00
-- url     : https://prove2.me/submissions/927383e3-600e-4a5b-8028-7bab931a3775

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

def gridExponentsRelative137d40n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221391790365, 10221391790368), (10444192637219, 10444192637222), (10668389954826, 10668389954829),
  (10893971456634, 10893971456637), (11120925143861, 11120925143864), (11349239294661, 11349239294664), (11578902453862, 11578902453865),
  (11809903423211, 11809903423214), (12042231252116, 12042231252119), (12275875228842, 12275875228845), (12510824872130, 12510824872133),
  (12747069923228, 12747069923231), (12984600338287, 12984600338290), (13223406281126, 13223406281129), (13463478116317, 13463478116320),
  (13704806402594, 13704806402597), (13947381886559, 13947381886562), (14191195496659, 14191195496662), (14436238337434, 14436238337437),
  (14682501684016, 14682501684019), (14929976976858, 14929976976861), (15178655816686, 15178655816689), (15428529959670, 15428529959673),
  (15679591312785, 15679591312788), (15931831929367, 15931831929370), (16185244004847, 16185244004850), (16439819872657, 16439819872660),
  (16695552000296, 16695552000299), (16952432985550, 16952432985553), (17210455552858, 17210455552861), (17469612549820, 17469612549823),
  (17729896943830, 17729896943833), (17991301818846, 17991301818849), (18253820372269, 18253820372272), (18517445911944, 18517445911947),
  (18782171853262, 18782171853265), (19047991716378, 19047991716381), (19314899123517, 19314899123520), (19582887796380, 19582887796383),
  (19851951553640, 19851951553643), (20122084308524, 20122084308527), (20393280066477, 20393280066480), (20665532922910, 20665532922913),
  (20938837061015, 20938837061018), (21213186749661, 21213186749664), (21488576341355, 21488576341358), (21765000270271, 21765000270274),
  (22042453050343, 22042453050346), (22320929273417, 22320929273420), (22600423607465, 22600423607468), (22880930794854, 22880930794857),
  (23162445650666, 23162445650669), (23444963061079, 23444963061082), (23728477981785, 23728477981788), (24012985436467, 24012985436470),
  (24298480515317, 24298480515320), (24584958373599, 24584958373602), (24872414230256, 24872414230259), (25160843366554, 25160843366557),
  (25450241124771, 25450241124774), (25740602906924, 25740602906927), (26031924173525, 26031924173528), (26324200442382, 26324200442385),
  (26617427287425, 26617427287428)
]

def supportGridRelative137d40n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative137d40n64[i.val]!⟩

theorem supportGridValidRelative137d40n64 : supportGridRelative137d40n64.Valid (137/97:ℚ) (137/97:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (17/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (11306742163/50000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1552980119343/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (61306742163/50000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(61306742163/50000000000:ℚ)) (y:=(2:ℚ)) (p:=(17/5:ℚ)) ⟨61306742163, 50000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13814328551943/10000000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13814328551943/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(17/5:ℚ)) ⟨13814328551943, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (17/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(12359/10000:ℚ),(2150439/1000000:ℚ),(361943/500000:ℚ),(11306742163/50000000000:ℚ),(1552980119343/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0150_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0150_0_valid : cap_relativeHlawka330Band2Box0150_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0150_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0150_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0150_1_valid : cap_relativeHlawka330Band2Box0150_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0150_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0150_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0150_2_valid : cap_relativeHlawka330Band2Box0150_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0150_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0150_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(525917/50000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0150_3_valid : cap_relativeHlawka330Band2Box0150_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0150_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0150_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(525917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0150_4_valid : cap_relativeHlawka330Band2Box0150_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0150_4) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0150_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(39971/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0150_5_valid : cap_relativeHlawka330Band2Box0150_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0150_5) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0150_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9957402570101/10000000000000:ℚ),(475953/25000000:ℚ),(475953/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0150_6_valid : cap_relativeHlawka330Band2Box0150_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0150_6) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0150_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0150_7_valid : cap_relativeHlawka330Band2Box0150_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0150_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0150_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(39971/20000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0150_8_valid : cap_relativeHlawka330Band2Box0150_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0150_8) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0150_9 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9966382282601/10000000000000:ℚ),(237087/20000000:ℚ),(475953/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0150_9_valid : cap_relativeHlawka330Band2Box0150_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0150_9) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0150_10 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1242435647937/1250000000000:ℚ),(262219/10000000:ℚ),(1900447/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0150_10_valid : cap_relativeHlawka330Band2Box0150_10.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0150_10) (p:=(17/5:ℚ)) (caps:=![⟨(33744603149/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0150 : ChartReplay 64 80 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative137d40n64 (by decide) (137/97:ℚ) 6628698166868639801597280843496970907296027082634500228181047661770493944322761390380358264570890859103578721480846459134600452296322412952018229826151995488723624427129341295397000385747906849385775823135430663572174938546669504088030214076870639729833431395846978637254489503291775500781933438672312124300675472309691381487128238188004241583237744742022700124610938613456481982800335538529958662763094017626275819145463825286538576372702658734382638480839739838933695832196298354716592770550819944079972980116819896654194175568193562928582965874040185651911048859790136355866565952717552892632294499002481379308482395315139857444525721777987922878556660492970397443623442624234231151821777048151085160177523620718862531543016276185279067992458018177810493259067008198487177124104560675281459441115560975317660704387326266425986526337317707474542703487444599752344140273316674257564708279094251473988030843622392204416238287141424242035875676672376077122446790040601355880068399354330578366405406654838258408198540881250113559528816970757318149298440220348996668994673096500894222378884448744048230876923765454717324002486908547869222499742905890347255356533508337073312228395484453139512156658904128513877319248485717103768799142879640743186785971704441027945813309593352279983604831700133530012316051559279874391416621169426533977867979766777500230649993057304244397702942646891116579332723592534467669898297300297057010849603140485093133868492012625916920935780385156584132625816699464259653007169359732999400959237129068191426812010566591292807092453429531462979769479378663861151349038004848353527368796822671581447749438369036195832556343808923954607365962054112955030200027457458370595348077736340099733248180992338718061512468704708868951549798117722327499681111377779313332061093699548383577010122349082422477310983424412442605019546866959763087542017061147415755623053966663014615009010058160868395928812487521570076506547420355710732917066598140900787169684375832525868971729500132339174185060964388001119163288526440424760332745636726252105393028474175642971 j.val
  caps := ![cap_relativeHlawka330Band2Box0150_0,cap_relativeHlawka330Band2Box0150_1,cap_relativeHlawka330Band2Box0150_2,cap_relativeHlawka330Band2Box0150_3,cap_relativeHlawka330Band2Box0150_4,cap_relativeHlawka330Band2Box0150_5,cap_relativeHlawka330Band2Box0150_6,cap_relativeHlawka330Band2Box0150_7,cap_relativeHlawka330Band2Box0150_8,cap_relativeHlawka330Band2Box0150_9,cap_relativeHlawka330Band2Box0150_10]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0150_0 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3824427358498278465360910796762641817484580002187847862751498226307165829213227180086573580906337091372377579516254596367634168453468532289951332635758346659576711384535732479845426490444320233809840834220450429021215323563162055288576543982813440 (-110121248945634957/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0150_1 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3832316557261904922275911824482358059656373853910918033202263869820852341356891073255362717459836003989496613536869048122058702933926068055292548417344428960951639381188953428450798129976510878667295660789023992762681480107694689927424422723387650 (-220696821197857881/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0150_2 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3832605521918617390684421378126960648055935524150812564661578467251416204655218181552510121112617276433257585425980910005831434717452900150269202648109952625572564128391251030278296828579493854152331419986363115636186487724048294117630593134428420 (-220713458766179451/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0150_3 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3826173675012546294727225750691686461872924701015340725335599368634762556001904115585090232998003543115317591236850716051428917959397243937488865877487414790648732388366445972938199492492269466226687943623744178670832787615954511266692885183398144 (-220343062665481629/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0150_4 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3832837000997777698930131188752638105793815196761838316803233987031961314586133906402892648418718235312023911413858790080422259374148742669716548366527220131545880199105918430396886183474554983562251230255365256172724920649597980399047150906310912 (-11036339758347873/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0150_5 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3833246823416085832836125858609385433535306362018959795278667938351749209971572053353455031962470050493616090219237803463917754991218597380568628163637808277559084010674502575582531441824784486861107319272793107961415929089502704920061762472444162 (-13796899517991561/3125000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0150_6 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3831212870638606351661839292105843207508201608694440472417147302606671922196427564408387184221626582757276128254857720135473615226773137016638669919374485102742965838772801780348826269556426164187966457557006231943636967425310374146751362137260290 (-1103166315425553/250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0150_7 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3833513205383293691254682333206524105384358448370586355181715557244457692814160205228020278634618937403220991663627741836936719958460525698587719780707807750682530151964798785077245020162397932275727881930952447256024618183069940216054765304873223 (-220765739569238883/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0150_8 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3833386851719176773123143125669912243131588826408888047757294626265597761907364833228029767764183541596079287138831744450796547355441731327797224796890640432038606417913802491352787873919989499877716057040889627838012641209555962166331938190762113 (-220758462603410481/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0150_9 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3832147721052709781688451015375658556885043629052460267780229578402064774350004043440230012707176055174952010431012821038251981716746159706879582667224007982867708981025273158509259728917910496104809763835272857601827925528807845864376395229495556 (-22068710272552713/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0150_10 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3832227919554424134750929044834401618829343677280935240500591343685617278161512239831286894500472280650338285029676795909788895619824156815452216356784018100269865917885850736033342141041835017533556090888319258225260680395714411041185946964263172 (-11034585941501817/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0150_11 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3833539252314671696835821173174187658383635208870080413491521000724231709178309264433387044740228959562623271492150498856729343644221289229673264467064233026701670252935001214381535513647715687123873821308728277409606533356275991963188001332723973 (-110383616386639281/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0150_12 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3833162379264557314893848287513057160862717722125279813376714148743569099293070920225509200277219057255446384684036780407996516830432617156553326007297042991674740511027759175197996166137641025881944865123716754614503684679449100619039182729707782 (-55186383294769893/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0150_13 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3831386812046351701281836525211289800854181414849074311354080443310026060646529737753096105091518779655009022287237391381686153551785173713324840978484565707703600717476353439929736188636765663416369936165358747587025812078571538238469208664375558 (-110321640322759623/25000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0150 : ChartTree 80 11 :=
  .split 2 false
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band2Box0150_0)
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band2Box0150_1)
        (.leaf leaf_relativeHlawka330Band2Box0150_2)))
    (.split 1 false
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band2Box0150_3)
        (.leaf leaf_relativeHlawka330Band2Box0150_4))
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band2Box0150_5)
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band2Box0150_6)
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band2Box0150_7)
              (.leaf leaf_relativeHlawka330Band2Box0150_8))))
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band2Box0150_9)
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band2Box0150_10)
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band2Box0150_11)
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band2Box0150_12)
                (.leaf leaf_relativeHlawka330Band2Box0150_13)))))))

private def supportIndex_relativeHlawka330Band2Box0150 {n : ℕ} (start : ℕ) (h : start+n≤80)
    (j : Fin n) : Fin 80 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0150_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0150.support (supportIndex_relativeHlawka330Band2Box0150 0 (by decide) j)).witness).Valid supportGridRelative137d40n64 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0150_through80 : ∀ j : Fin 16, ((model_relativeHlawka330Band2Box0150.support (supportIndex_relativeHlawka330Band2Box0150 64 (by decide) j)).witness).Valid supportGridRelative137d40n64 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0150 : ∀ j, ((model_relativeHlawka330Band2Box0150.support j).witness).Valid supportGridRelative137d40n64 (137/97:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0150 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0150_through64 a
    rwa [hEq] at hValid
  by_cases ht80 : j.val<80
  · let a : Fin 16 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0150 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0150_through80 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0150_0_valid : leaf_relativeHlawka330Band2Box0150_0.Valid model_relativeHlawka330Band2Box0150 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0150) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band2Box0150_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0150_1_valid : leaf_relativeHlawka330Band2Box0150_1.Valid model_relativeHlawka330Band2Box0150 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0150) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band2Box0150_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0150_2_valid : leaf_relativeHlawka330Band2Box0150_2.Valid model_relativeHlawka330Band2Box0150 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0150) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0150_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0150_3_valid : leaf_relativeHlawka330Band2Box0150_3.Valid model_relativeHlawka330Band2Box0150 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0150) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0150_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0150_4_valid : leaf_relativeHlawka330Band2Box0150_4.Valid model_relativeHlawka330Band2Box0150 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0150) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0150_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0150_5_valid : leaf_relativeHlawka330Band2Box0150_5.Valid model_relativeHlawka330Band2Box0150 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0150) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0150_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0150_6_valid : leaf_relativeHlawka330Band2Box0150_6.Valid model_relativeHlawka330Band2Box0150 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0150) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band2Box0150_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0150_7_valid : leaf_relativeHlawka330Band2Box0150_7.Valid model_relativeHlawka330Band2Box0150 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0150) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band2Box0150_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0150_8_valid : leaf_relativeHlawka330Band2Box0150_8.Valid model_relativeHlawka330Band2Box0150 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0150) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0150_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0150_9_valid : leaf_relativeHlawka330Band2Box0150_9.Valid model_relativeHlawka330Band2Box0150 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0150) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band2Box0150_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0150_10_valid : leaf_relativeHlawka330Band2Box0150_10.Valid model_relativeHlawka330Band2Box0150 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0150) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band2Box0150_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0150_11_valid : leaf_relativeHlawka330Band2Box0150_11.Valid model_relativeHlawka330Band2Box0150 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0150) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false) leaf_relativeHlawka330Band2Box0150_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0150_12_valid : leaf_relativeHlawka330Band2Box0150_12.Valid model_relativeHlawka330Band2Box0150 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0150) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0150_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0150_13_valid : leaf_relativeHlawka330Band2Box0150_13.Valid model_relativeHlawka330Band2Box0150 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0150) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0150_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0150 : tree_relativeHlawka330Band2Box0150.Valid model_relativeHlawka330Band2Box0150 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band2Box0150_0_valid,⟨leaf_relativeHlawka330Band2Box0150_1_valid,leaf_relativeHlawka330Band2Box0150_2_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0150_3_valid,leaf_relativeHlawka330Band2Box0150_4_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0150_5_valid,⟨leaf_relativeHlawka330Band2Box0150_6_valid,⟨leaf_relativeHlawka330Band2Box0150_7_valid,leaf_relativeHlawka330Band2Box0150_8_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band2Box0150_9_valid,⟨leaf_relativeHlawka330Band2Box0150_10_valid,⟨leaf_relativeHlawka330Band2Box0150_11_valid,⟨leaf_relativeHlawka330Band2Box0150_12_valid,leaf_relativeHlawka330Band2Box0150_13_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0150 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(137/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0150.orders model_relativeHlawka330Band2Box0150.signs := by
    simpa only [model_relativeHlawka330Band2Box0150,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0150.orders model_relativeHlawka330Band2Box0150.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0150.orders model_relativeHlawka330Band2Box0150.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0150.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0150_0_valid
    · exact cap_relativeHlawka330Band2Box0150_1_valid
    · exact cap_relativeHlawka330Band2Box0150_2_valid
    · exact cap_relativeHlawka330Band2Box0150_3_valid
    · exact cap_relativeHlawka330Band2Box0150_4_valid
    · exact cap_relativeHlawka330Band2Box0150_5_valid
    · exact cap_relativeHlawka330Band2Box0150_6_valid
    · exact cap_relativeHlawka330Band2Box0150_7_valid
    · exact cap_relativeHlawka330Band2Box0150_8_valid
    · exact cap_relativeHlawka330Band2Box0150_9_valid
    · exact cap_relativeHlawka330Band2Box0150_10_valid
  have hExtra : model_relativeHlawka330Band2Box0150.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0150.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0150,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0150.signs i (model_relativeHlawka330Band2Box0150.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0150 p (17/5 : ℝ) (137/40:ℚ) (137/97:ℚ) supportGridRelative137d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative137d40n64,support_relativeHlawka330Band2Box0150,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0150 valid_relativeHlawka330Band2Box0150
private def model_relativeHlawka330Band2Box0151 : ChartReplay 64 71 7 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative137d40n64 (by decide) (137/97:ℚ) 35991785359512488022449653628316177771188489742986038331456879489957153944729066035033974721379567859155572838252861337192337156641795965555425374352397491242475502280587728694850633402185748576964927408602596049428376094570281582497091896607864107102810565114535689716678430512004803102408054947573075749323225696079850327687085447228655820649036511230638251812648957657267310619626495091755733468617483959940427396353811532734203513284709637183513102165374360218760408508525765959694975101315605460568254155676597822162699871707852899743791555577568334410057732927392827192301596421771425052385000709230786726871363254241894516851588058719282160577758351781190202908173161413704645196656657737475362807341957874731520332725133517251921949312302077620819383851664081178794575867019373705499532436463753208264915625799022888312887728685913189788068218339171219870582488293780533626906421666354722044219097146563600134369379994247314596209062919705404409532234139661541308910444127169958371600036168960526780191442976569548495982459299926023724726465781695187322654490842241075797116618610918006018501758964802262825526489094962218597206046666973534502885700881828128239039969118877210255668866474432325536005239332810271921438095883019693390713740310619395659115676324535766263630984267248340841525640557702236216984425155572996384413264236814939041254366151630914778116001606371857932932362193176973526944340354030977218746573885434817475137024587112347016383773089236575135767136593416853266262388886527582962851759119941836599951167206792943518921683090365270487507047005059876642860010104189328806556816168471544562739288532136186924056256236679545854751001138130423486392844153234413543284809950582076630550350730267295382438059389522415999936299587946037532751789883358469174862640220895024240942954934075729132911662970129514547275 j.val
  caps := ![cap_relativeHlawka330Band2Box0150_2,cap_relativeHlawka330Band2Box0150_7,cap_relativeHlawka330Band2Box0150_5,cap_relativeHlawka330Band2Box0150_1,cap_relativeHlawka330Band2Box0150_4,cap_relativeHlawka330Band2Box0150_3,cap_relativeHlawka330Band2Box0150_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0151_0 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 3832951659589705319310699601283442358067434880144280280472611152783432051255440536890452934936703652880920047107035061489841247498357957434937062574545054200317483961226818649287258670374482368048349294218583221069889388920710588191583125684330625 (-13795837510679343/3125000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0151_1 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 3832878155149355380357560444385342388875233194103166834682393015702672662157270567616635502616318587972408240329395749756290050810001783329094760393212611948043063315031546989684349529653589633979106620729274703218013611349454603867021302016589953 (-27591145460626983/6250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0151_2 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 3817712511682780873772885558181205244301242064944786585096637756985561010164841107154940679497784117621620907060167531636869166849572795090148634338588488369331127805089085712927316060112112380417466434250207322604912530776269906486343897542168705 (-27481975045497117/6250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0151_3 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 3832901909950772729309103184578794859518425577988519264657668391207553357171044041538182928681887894031081868148875064652099965768410021714624147455957270721029603998771179704906040122341406411416020645910675827533922909681240166573421669189468289 (-110365266035958357/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0151_4 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 3813822350387547915255011856861674810085521207998433776670217719615902027155234086546310507951755982284197652946948834553272814140253702968450830208275620403434012139577059693924800662042189735427561335225394240086539533912568377344753585213104257 (-2745397150637763/625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0151_5 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 3833408626953808811685312106188418859486158975763726326370396377870750207977443357223671340500203601128350055035649098219541196609869961984018532218015352981568099374056566036612120668559679494137878703104807361751279472006344218981032211839946880 (-68987410198803/15625000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0151_6 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 3833001513416363753617155297474282872871466192052071373329273631787420131503940532417622582107389529288098894415390027874292654171746050798222470193883622378514999183107076173134332872031535070293375614454745959558651739399099519258867488681033990 (-220736272677335169/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0151_7 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 3833192176954054303554811280541491582845897731607359178351827212460514881220626341602189597674148598852024684187330574913764868898423346457802780253815319076596424019662907583294622791642332030288208632964385969476691728251636012201235167516754182 (-220747244824811283/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0151_8 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 3831731855746322197028929547108285053390162689804934481712077440060025031974704252602299527232721109734595846880721391371779271338584610042535682923908914327995125651161100653060296150573028760961810196937677143855375154734818534776235986706170116 (-1765305208893807/400000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0151_9 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 3831918794572824922801760285850322323828607824234526203207641690473906825997256184643098777214132947081909091003692352553348392403103519200799431443165935033975642651165949771496502784849249218675741630685668924328779481568825000369602264903417984 (-110336957206836369/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0151_10 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 3832606225185765217045158410702977806094338817993647117264028953536681652463405487174697639365139500982887959338629908528811707890581731982633814619572914824374434423024861198120971333734369956717100383699272894113406898691539987599805964914983174 (-220713505206165681/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0151_11 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 3827836380877088987663490548442452439893193134052864675335248348219212547527862430399316033156650208106766058206536749028229201827214637409938651130614774081495984580984360006324296449680897228019499541658013476737377095109808642873343853431554310 (-220438813172918163/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0151_12 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 3830336573726242327255675241458958841583736768692345511528581197932228671714181623943913844135871046594559756508603919445456438432840115260314390548861302758067516719781117707206059935890014982013464530295218574770657824046454159755775809389265156 (-220582796452026999/50000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0151 : ChartTree 71 7 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band2Box0151_0)
          (.leaf leaf_relativeHlawka330Band2Box0151_1))
        (.leaf leaf_relativeHlawka330Band2Box0151_2))
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band2Box0151_3)
        (.leaf leaf_relativeHlawka330Band2Box0151_4)))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0151_5)
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0151_6)
            (.leaf leaf_relativeHlawka330Band2Box0151_7)))
        (.leaf leaf_relativeHlawka330Band2Box0151_8))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0151_9)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0151_10)
            (.leaf leaf_relativeHlawka330Band2Box0151_11)))
        (.leaf leaf_relativeHlawka330Band2Box0151_12)))

private def supportIndex_relativeHlawka330Band2Box0151 {n : ℕ} (start : ℕ) (h : start+n≤71)
    (j : Fin n) : Fin 71 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0151_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0151.support (supportIndex_relativeHlawka330Band2Box0151 0 (by decide) j)).witness).Valid supportGridRelative137d40n64 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0151_through71 : ∀ j : Fin 7, ((model_relativeHlawka330Band2Box0151.support (supportIndex_relativeHlawka330Band2Box0151 64 (by decide) j)).witness).Valid supportGridRelative137d40n64 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0151 : ∀ j, ((model_relativeHlawka330Band2Box0151.support j).witness).Valid supportGridRelative137d40n64 (137/97:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0151 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0151_through64 a
    rwa [hEq] at hValid
  by_cases ht71 : j.val<71
  · let a : Fin 7 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0151 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0151_through71 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0151_0_valid : leaf_relativeHlawka330Band2Box0151_0.Valid model_relativeHlawka330Band2Box0151 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0151) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band2Box0151_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0151_1_valid : leaf_relativeHlawka330Band2Box0151_1.Valid model_relativeHlawka330Band2Box0151 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0151) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0151_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0151_2_valid : leaf_relativeHlawka330Band2Box0151_2.Valid model_relativeHlawka330Band2Box0151 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0151) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0151_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0151_3_valid : leaf_relativeHlawka330Band2Box0151_3.Valid model_relativeHlawka330Band2Box0151 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0151) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band2Box0151_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0151_4_valid : leaf_relativeHlawka330Band2Box0151_4.Valid model_relativeHlawka330Band2Box0151 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0151) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0151_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0151_5_valid : leaf_relativeHlawka330Band2Box0151_5.Valid model_relativeHlawka330Band2Box0151 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0151) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0151_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0151_6_valid : leaf_relativeHlawka330Band2Box0151_6.Valid model_relativeHlawka330Band2Box0151 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0151) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0151_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0151_7_valid : leaf_relativeHlawka330Band2Box0151_7.Valid model_relativeHlawka330Band2Box0151 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0151) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0151_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0151_8_valid : leaf_relativeHlawka330Band2Box0151_8.Valid model_relativeHlawka330Band2Box0151 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0151) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0151_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0151_9_valid : leaf_relativeHlawka330Band2Box0151_9.Valid model_relativeHlawka330Band2Box0151 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0151) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band2Box0151_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0151_10_valid : leaf_relativeHlawka330Band2Box0151_10.Valid model_relativeHlawka330Band2Box0151 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0151) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0151_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0151_11_valid : leaf_relativeHlawka330Band2Box0151_11.Valid model_relativeHlawka330Band2Box0151 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0151) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0151_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0151_12_valid : leaf_relativeHlawka330Band2Box0151_12.Valid model_relativeHlawka330Band2Box0151 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0151) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0151_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0151 : tree_relativeHlawka330Band2Box0151.Valid model_relativeHlawka330Band2Box0151 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0151_0_valid,leaf_relativeHlawka330Band2Box0151_1_valid⟩,leaf_relativeHlawka330Band2Box0151_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0151_3_valid,leaf_relativeHlawka330Band2Box0151_4_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0151_5_valid,⟨leaf_relativeHlawka330Band2Box0151_6_valid,leaf_relativeHlawka330Band2Box0151_7_valid⟩⟩,leaf_relativeHlawka330Band2Box0151_8_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0151_9_valid,⟨leaf_relativeHlawka330Band2Box0151_10_valid,leaf_relativeHlawka330Band2Box0151_11_valid⟩⟩,leaf_relativeHlawka330Band2Box0151_12_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0151 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(137/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0151.orders model_relativeHlawka330Band2Box0151.signs := by
    simpa only [model_relativeHlawka330Band2Box0151,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0151.orders model_relativeHlawka330Band2Box0151.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0151.orders model_relativeHlawka330Band2Box0151.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0151.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0150_2_valid
    · exact cap_relativeHlawka330Band2Box0150_7_valid
    · exact cap_relativeHlawka330Band2Box0150_5_valid
    · exact cap_relativeHlawka330Band2Box0150_1_valid
    · exact cap_relativeHlawka330Band2Box0150_4_valid
    · exact cap_relativeHlawka330Band2Box0150_3_valid
    · exact cap_relativeHlawka330Band2Box0150_6_valid
  have hExtra : model_relativeHlawka330Band2Box0151.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0151.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0151,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0151.signs i (model_relativeHlawka330Band2Box0151.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0151 p (17/5 : ℝ) (137/40:ℚ) (137/97:ℚ) supportGridRelative137d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative137d40n64,support_relativeHlawka330Band2Box0151,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0151 valid_relativeHlawka330Band2Box0151
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(137/40 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0150 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0151 p ha hb X h he ht

#print axioms solution
