-- Prove2me | solution 1 for Hlawka330.b2r31
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:49:34.469592+00:00
-- url     : https://prove2.me/submissions/8c4cccc7-62e0-4372-8713-3fe371a4b1c1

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

def gridExponentsRelative137d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110518964500, 10110518964503), (10221391790365, 10221391790368), (10332616875490, 10332616875493),
  (10444192637219, 10444192637222), (10556117511963, 10556117511966), (10668389954826, 10668389954829), (10781008439243, 10781008439246),
  (10893971456634, 10893971456637), (11007277516053, 11007277516056), (11120925143861, 11120925143864), (11234912883396, 11234912883399),
  (11349239294661, 11349239294664), (11463902954013, 11463902954016), (11578902453862, 11578902453865), (11694236402379, 11694236402382),
  (11809903423211, 11809903423214), (11925902155201, 11925902155204), (12042231252116, 12042231252119), (12158889382387, 12158889382390),
  (12275875228842, 12275875228845), (12393187488462, 12393187488465), (12510824872130, 12510824872133), (12628786104394, 12628786104397),
  (12747069923228, 12747069923231), (12865675079808, 12865675079811), (12984600338287, 12984600338290), (13103844475575, 13103844475578),
  (13223406281126, 13223406281129), (13343284556732, 13343284556735), (13463478116317, 13463478116320), (13583985785738, 13583985785741),
  (13704806402594, 13704806402597), (13825938816031, 13825938816034), (13947381886559, 13947381886562), (14069134485870, 14069134485873),
  (14191195496659, 14191195496662), (14313563812452, 14313563812455), (14436238337434, 14436238337437), (14559217986286, 14559217986289),
  (14682501684016, 14682501684019), (14806088365808, 14806088365811), (14929976976858, 14929976976861), (15054166472226, 15054166472229),
  (15178655816686, 15178655816689), (15303443984579, 15303443984582), (15428529959670, 15428529959673), (15553912735007, 15553912735010),
  (15679591312785, 15679591312788), (15805564704210, 15805564704213), (15931831929367, 15931831929370), (16058392017092, 16058392017095),
  (16185244004847, 16185244004850), (16312386938589, 16312386938592), (16439819872657, 16439819872660), (16567541869647, 16567541869650),
  (16695552000296, 16695552000299), (16823849343371, 16823849343374), (16952432985550, 16952432985553), (17081302021319, 17081302021322),
  (17210455552858, 17210455552861), (17339892689939, 17339892689942), (17469612549820, 17469612549823), (17599614257141, 17599614257144),
  (17729896943830, 17729896943833), (17860459748998, 17860459749001), (17991301818846, 17991301818849), (18122422306571, 18122422306574),
  (18253820372269, 18253820372272), (18385495182851, 18385495182854), (18517445911944, 18517445911947), (18649671739811, 18649671739814),
  (18782171853262, 18782171853265), (18914945445568, 18914945445571), (19047991716378, 19047991716381), (19181309871640, 19181309871643),
  (19314899123517, 19314899123520), (19448758690310, 19448758690313), (19582887796380, 19582887796383), (19717285672072, 19717285672075),
  (19851951553640, 19851951553643), (19986884683173, 19986884683176), (20122084308524, 20122084308527), (20257549683236, 20257549683239),
  (20393280066477, 20393280066480), (20529274722966, 20529274722969), (20665532922910, 20665532922913), (20802053941933, 20802053941936),
  (20938837061015, 20938837061018), (21075881566425, 21075881566428), (21213186749661, 21213186749664), (21350751907382, 21350751907385),
  (21488576341355, 21488576341358), (21626659358387, 21626659358390), (21765000270271, 21765000270274), (21903598393727, 21903598393730),
  (22042453050343, 22042453050346), (22181563566521, 22181563566524), (22320929273417, 22320929273420), (22460549506895, 22460549506898),
  (22600423607465, 22600423607468), (22740550920234, 22740550920237), (22880930794854, 22880930794857), (23021562585469, 23021562585472),
  (23162445650666, 23162445650669), (23303579353428, 23303579353431), (23444963061079, 23444963061082), (23586596145241, 23586596145244),
  (23728477981785, 23728477981788), (23870607950784, 23870607950787), (24012985436467, 24012985436470), (24155609827176, 24155609827179),
  (24298480515317, 24298480515320), (24441596897322, 24441596897325), (24584958373599, 24584958373602), (24728564348497, 24728564348500),
  (24872414230256, 24872414230259), (25016507430972, 25016507430975), (25160843366554, 25160843366557), (25305421456682, 25305421456685),
  (25450241124771, 25450241124774), (25595301797931, 25595301797934), (25740602906924, 25740602906927), (25886143886135, 25886143886138),
  (26031924173525, 26031924173528), (26177943210603, 26177943210606), (26324200442382, 26324200442385), (26470695317348, 26470695317351),
  (26617427287425, 26617427287428)
]

def supportGridRelative137d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative137d40n128[i.val]!⟩

theorem supportGridValidRelative137d40n128 : supportGridRelative137d40n128.Valid (137/97:ℚ) (137/97:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (273/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2252195505927/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1545792156999/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12252195505927/10000000000000 : ℝ) ^ (273/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12252195505927/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(273/80:ℚ)) ⟨12252195505927, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6898993831463/5000000000000 : ℝ) ^ (273/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6898993831463/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(273/80:ℚ)) ⟨6898993831463, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (273/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2741339/2210000:ℚ),(3314729133/1547000000:ℚ),(361943/500000:ℚ),(2252195505927/10000000000000:ℚ),(1545792156999/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0310_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(194131/100000000:ℚ),(1030643/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0310_0_valid : cap_relativeHlawka330Band2Box0310_0.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0310_0) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0310_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(194131/100000000:ℚ),(194131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0310_1_valid : cap_relativeHlawka330Band2Box0310_1.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0310_1) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0310_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(373431/20000000:ℚ),(97009/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0310_2_valid : cap_relativeHlawka330Band2Box0310_2.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0310_2) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0310_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(97009/50000000:ℚ),(373431/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0310_3_valid : cap_relativeHlawka330Band2Box0310_3.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0310_3) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0310_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(1030643/100000000:ℚ),(194131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0310_4_valid : cap_relativeHlawka330Band2Box0310_4.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0310_4) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0310_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(373431/20000000:ℚ),(1030043/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0310_5_valid : cap_relativeHlawka330Band2Box0310_5.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0310_5) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0310_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4979100096439/5000000000000:ℚ),(1866067/100000000:ℚ),(1866067/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0310_6_valid : cap_relativeHlawka330Band2Box0310_6.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0310_6) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0310_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000000351/5000000000000:ℚ),(1030643/100000000:ℚ),(1030643/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0310_7_valid : cap_relativeHlawka330Band2Box0310_7.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0310_7) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0310_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(1030043/100000000:ℚ),(373431/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0310_8_valid : cap_relativeHlawka330Band2Box0310_8.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0310_8) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0310 : ChartReplay 128 80 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative137d40n128 (by decide) (137/97:ℚ) 7014385068483609532103373982066760305852275251523827289296481107914539385176418149101896508051648881340034788792092026953452269322013667049374331430983191032570472516259337076207615634259219879862250085844539694610197434241041970662680995790745695640971387280436005153788602968572838447118432250926608432856286003044525895691094930288220384145318410748760401057453023048418473122868246930533875134742358732564095298533526871039487701020650115317822805229280725906957561011850391739025489586487446096769592377179162052164572716248518902187561393875719206268776439896736511646146635127526339924883238815296449281383427221918673968245369988312456170480390526392447237100880835092742044606880957719565852954239982282409227234318002363047010088024961401070306537400334040611371049340138908488891393088306105187127840018965241112536361355037875743503987439765825883222084567828433819270694855604207240807799306838446311789078771018042821146832492778036324462635285065884581939050331554646581998861398280065525116167590750837430334159467229834063332342646295609449314146149539132243432255079533059049783277318850561471894663234047054883619839104815859462654966961588590721367757750065360840926206805898160392205018934846273726983238317562494010393369626085397335993486983673091140326199808835232943944324258812554856766639291176207757104438534749517608562343984009095972047114537332138377442748030166153604551648020563130200907329485913598102622759058883516364527204919621727071361851007289727830106535823939780049668157131864744979662365983866522995001108779550689311462940719230010612425062518774379788079807537331177442850771361425976035248619746444228851253314607871137998283401967607649529726885854328720319855848594822173820331974130094891673388828889784881715479193548493295228084925305573754750295583290034240671872895274775355348449555685560743758640267491277396798988280856745733455485131919243954444847745553257711432667101821346569651252777347397593229930523717483161248816288172567084490935577279833107818928080733351366998576545815419799817084400780640564318994188 j.val
  caps := ![cap_relativeHlawka330Band2Box0310_0,cap_relativeHlawka330Band2Box0310_1,cap_relativeHlawka330Band2Box0310_2,cap_relativeHlawka330Band2Box0310_3,cap_relativeHlawka330Band2Box0310_4,cap_relativeHlawka330Band2Box0310_5,cap_relativeHlawka330Band2Box0310_6,cap_relativeHlawka330Band2Box0310_7,cap_relativeHlawka330Band2Box0310_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0310_0 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3856513896043159279477109244321120125780461627410277037573216682630516492124777013500573862598818687183893354810383460445844196168894301396122076177668840912561356497757567776557100533099249079252601308125535432176190393014726348959146781798125697 (-245409786604043533765149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0310_1 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3856424529021600181355490058988268494511020584265572177578877735348475061495186958590430381969896730388097446898229456784836664199681201542975673730375285320272010687843814958041001566066861829189356624258267060454086808423305383016215521789526145 (-490808203508124051570447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0310_2 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3856267700447770351384576116824218598356407770939343400693932366600912140316871302079728600620803217759264465552742637333500043064652273525751046281467210804564295678146412419015793625854679193017553694496075930133627963540761859473730182008492161 (-490788248047123299190149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0310_3 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3856356364202182177892228644777558040039257178156639767256161416498502509917289323781066213294481334922435135232103739764185667087833643527198421691551750458737199490902290747590523995567032648353723753295856011121685162472219775877410263796871297 (-490799531069991026670447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0310_4 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3856323571115577520695837992729682788657340004758708200624497930360089605341414843693091574131013598077587859567006511326523076210716527075341712466155400469999604462143201917565543692966289762933049073765670643051122990826154420905844931209023617 (-245397680468444461315149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0310_5 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3856524601331955977800111553878323739923935580033034000454459566210768405730529655830225357337994124682974855487970798974941879725838113692224342005575081682877569108645914212393227023688594724280377679077194666087527161577965591366370728648269955 (-245410477715557630015149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0310_6 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3854732364077668476039009225184922025325706131462756510515596904097099778897112574885198057779182014536793120048734064164924187548905845256184411142427406343346465917896502956730817630353792601639019449826844871826903364005731052320247371154960515 (-490592851856387250120447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0310_7 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3856986752035403617902350392176944132215650044000916475068530044240718424684242759702291757292564953583595159097888911513820062776131604485225993254305960094655985348524781224672063951998526913443992794683059246077984181236699779402728125200568582 (-122719942436692646966511/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0310_8 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3855788697379721015697073939854165974928036885143470607705862704273913803808045166282696742878405636363968993330570367172282231431451516640782176417992907310198974924112040079649575483347859458728383693856205683390508561413010294907142521719066886 (-490727279570231757490149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0310_9 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3856437969238191480634980142180854259228042415421257773439686634955106144289050132725665286565135590747464334810198465013277722795160393694193050631232614430000315208169810988485371486725949092138719458859281611469683169893021413750995961979916419 (-490809917151635932690149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0310_10 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3855768797524147610657505473528988589235751046584134222285374650948231423478184281888387758691117963836531785184598117558359717192584069146320273682327712516510578754065439865235687882000146723998255173970571251522451890574091622839727606641692934 (-98144951110355420245179/22100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0310_11 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3855808414906774487020741548383217317470714948170941283815002465426411126363656902579760811702651206427328212114048159160949369565074489391425130835226953117415766291724504370084378260552189028508735058447743348116681041769457028804428096718475526 (-245364896362981216617873/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0310_12 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3853422646227166134873182631316886436824045074417742712952100381321315210473543335038044866842050287034572568873380195002372032821795268422306778673876618781363904377084970190356739282033015530499917229809388617221691625295957802122415153464971527 (-98085231853458220340967/22100000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0310 : ChartTree 80 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0310_0)
            (.leaf leaf_relativeHlawka330Band2Box0310_1))
          (.leaf leaf_relativeHlawka330Band2Box0310_2))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band2Box0310_3)
          (.leaf leaf_relativeHlawka330Band2Box0310_4)))
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band2Box0310_5)
            (.leaf leaf_relativeHlawka330Band2Box0310_6))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band2Box0310_7)
            (.leaf leaf_relativeHlawka330Band2Box0310_8)))
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0310_9)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0310_10)
            (.leaf leaf_relativeHlawka330Band2Box0310_11)))))
    (.leaf leaf_relativeHlawka330Band2Box0310_12)

private def supportIndex_relativeHlawka330Band2Box0310 {n : ℕ} (start : ℕ) (h : start+n≤80)
    (j : Fin n) : Fin 80 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0310_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0310.support (supportIndex_relativeHlawka330Band2Box0310 0 (by decide) j)).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0310_through80 : ∀ j : Fin 16, ((model_relativeHlawka330Band2Box0310.support (supportIndex_relativeHlawka330Band2Box0310 64 (by decide) j)).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0310 : ∀ j, ((model_relativeHlawka330Band2Box0310.support j).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0310 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0310_through64 a
    rwa [hEq] at hValid
  by_cases ht80 : j.val<80
  · let a : Fin 16 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0310 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0310_through80 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0310_0_valid : leaf_relativeHlawka330Band2Box0310_0.Valid model_relativeHlawka330Band2Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0310_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0310_1_valid : leaf_relativeHlawka330Band2Box0310_1.Valid model_relativeHlawka330Band2Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0310_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0310_2_valid : leaf_relativeHlawka330Band2Box0310_2.Valid model_relativeHlawka330Band2Box0310 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0310) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0310_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0310_3_valid : leaf_relativeHlawka330Band2Box0310_3.Valid model_relativeHlawka330Band2Box0310 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0310) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0310_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0310_4_valid : leaf_relativeHlawka330Band2Box0310_4.Valid model_relativeHlawka330Band2Box0310 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0310) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0310_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0310_5_valid : leaf_relativeHlawka330Band2Box0310_5.Valid model_relativeHlawka330Band2Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0310_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0310_6_valid : leaf_relativeHlawka330Band2Box0310_6.Valid model_relativeHlawka330Band2Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0310_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0310_7_valid : leaf_relativeHlawka330Band2Box0310_7.Valid model_relativeHlawka330Band2Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka330Band2Box0310_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0310_8_valid : leaf_relativeHlawka330Band2Box0310_8.Valid model_relativeHlawka330Band2Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka330Band2Box0310_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0310_9_valid : leaf_relativeHlawka330Band2Box0310_9.Valid model_relativeHlawka330Band2Box0310 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0310) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band2Box0310_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0310_10_valid : leaf_relativeHlawka330Band2Box0310_10.Valid model_relativeHlawka330Band2Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0310_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0310_11_valid : leaf_relativeHlawka330Band2Box0310_11.Valid model_relativeHlawka330Band2Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0310_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0310_12_valid : leaf_relativeHlawka330Band2Box0310_12.Valid model_relativeHlawka330Band2Box0310 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0310) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band2Box0310_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0310 : tree_relativeHlawka330Band2Box0310.Valid model_relativeHlawka330Band2Box0310 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0310_0_valid,leaf_relativeHlawka330Band2Box0310_1_valid⟩,leaf_relativeHlawka330Band2Box0310_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0310_3_valid,leaf_relativeHlawka330Band2Box0310_4_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0310_5_valid,leaf_relativeHlawka330Band2Box0310_6_valid⟩,⟨leaf_relativeHlawka330Band2Box0310_7_valid,leaf_relativeHlawka330Band2Box0310_8_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0310_9_valid,⟨leaf_relativeHlawka330Band2Box0310_10_valid,leaf_relativeHlawka330Band2Box0310_11_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band2Box0310_12_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0310 (p : ℝ) (hpa : (273/80 : ℝ)≤p) (hpb : p≤(137/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0310.orders model_relativeHlawka330Band2Box0310.signs := by
    simpa only [model_relativeHlawka330Band2Box0310,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0310.orders model_relativeHlawka330Band2Box0310.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0310.orders model_relativeHlawka330Band2Box0310.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0310.caps j).Valid (273/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0310_0_valid
    · exact cap_relativeHlawka330Band2Box0310_1_valid
    · exact cap_relativeHlawka330Band2Box0310_2_valid
    · exact cap_relativeHlawka330Band2Box0310_3_valid
    · exact cap_relativeHlawka330Band2Box0310_4_valid
    · exact cap_relativeHlawka330Band2Box0310_5_valid
    · exact cap_relativeHlawka330Band2Box0310_6_valid
    · exact cap_relativeHlawka330Band2Box0310_7_valid
    · exact cap_relativeHlawka330Band2Box0310_8_valid
  have hExtra : model_relativeHlawka330Band2Box0310.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0310.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0310,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0310.signs i (model_relativeHlawka330Band2Box0310.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0310 p (273/80 : ℝ) (137/40:ℚ) (137/97:ℚ) supportGridRelative137d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative137d40n128,support_relativeHlawka330Band2Box0310,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0310 valid_relativeHlawka330Band2Box0310
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (273/80 : ℝ)≤p) (hb : p≤(137/40 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0310 p ha hb X h he ht

#print axioms solution
