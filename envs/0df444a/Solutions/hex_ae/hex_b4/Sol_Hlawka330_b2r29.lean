-- Prove2me | solution 1 for Hlawka330.b2r29
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:49:00.369923+00:00
-- url     : https://prove2.me/submissions/3f03eb0a-c715-4d7c-8e77-917c29e0e07e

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
private def cap_relativeHlawka330Band2Box0290_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(194131/100000000:ℚ),(194131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0290_0_valid : cap_relativeHlawka330Band2Box0290_0.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0290_0) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0290_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(1030643/100000000:ℚ),(194131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0290_1_valid : cap_relativeHlawka330Band2Box0290_1.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0290_1) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0290_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(373431/20000000:ℚ),(97009/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0290_2_valid : cap_relativeHlawka330Band2Box0290_2.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0290_2) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0290_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(97009/50000000:ℚ),(373431/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0290_3_valid : cap_relativeHlawka330Band2Box0290_3.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0290_3) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0290_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(373431/20000000:ℚ),(1030043/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0290_4_valid : cap_relativeHlawka330Band2Box0290_4.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0290_4) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0290_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(1030043/100000000:ℚ),(373431/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0290_5_valid : cap_relativeHlawka330Band2Box0290_5.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0290_5) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0290_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000000351/5000000000000:ℚ),(1030643/100000000:ℚ),(1030643/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0290_6_valid : cap_relativeHlawka330Band2Box0290_6.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0290_6) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0290_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4979100096439/5000000000000:ℚ),(1866067/100000000:ℚ),(1866067/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0290_7_valid : cap_relativeHlawka330Band2Box0290_7.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0290_7) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0290 : ChartReplay 128 88 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative137d40n128 (by decide) (137/97:ℚ) 9035368141585831776206816831766248774185632463165289904825499135714907760417701654596926541719613632894806268601407425760406155759937354327061038646664141918863539166808895031081266408577199553397938099058865273249135819143185999307122355075693751710889908458997048117244341504425936352636730401448795044138899642648441368747731419675890774607264315121783227577777557468954959197424303838820422806598069423752154836868404711828819521149607092662407256916532152824073987839688214696078534584253502397948023461023094640568287683836163206839102805855383591494253959545103982959430348305805925926455978099250711728319225659429627151120000498516475425779809089082798558726285860076720623472935567595956291653947576108126229885153825175937133648985641072066056912508863043684796447521683133945084052441519058624369519983790305055039960964649053404815858662746082294694416926208060879596402313182794380887820474748052053609237636331999445576371855462185939662845507773170777330195168369411755150800576988065383763799943414732480857361820601591680639422614019547588963880989103465964620390097016349385296425450825864449195210915623836418111464416699286825934112453714324125639070565122868302433012936971641754395108766596635335012386136182433311283684994496495563329447131851407057918618076921593829096232917342714539433958140451593394815148210458941525443176606149251801899777068118374210621826621093173886519669450332146642502602207403099851037027400992333145652543672219523489656193511755294674651482016952078021028387708340427978063701903617934333303788891871748839316725664209357529153276137521092635208809917704145672261544365770277287369414847706010991127649256725018670124733268877156671439412760326581796832776401180037345141471512590769285990370568057429258670748571259250418517997073648191411615666680010185832283864470002469835651733613130547021245853220313712135286424785586804838089437871733995529859418033530695689828433273005920489433225383306518567786980863308783748194843087984328594100509567654873730922174279756149831374921830123891691413845024073588026089301409575684734692609891708282089226970220280761513670229957067207680135834437522594149969367316634269318554997607696994647321087396036353694200882313041860269114156189951347091988454821080448397454467736382620 j.val
  caps := ![cap_relativeHlawka330Band2Box0290_0,cap_relativeHlawka330Band2Box0290_1,cap_relativeHlawka330Band2Box0290_2,cap_relativeHlawka330Band2Box0290_3,cap_relativeHlawka330Band2Box0290_4,cap_relativeHlawka330Band2Box0290_5,cap_relativeHlawka330Band2Box0290_6,cap_relativeHlawka330Band2Box0290_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0290_0 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3856731830718002728469192967822536626428676604957847329589159370702149748490872353336691121553601729482159999152610314218554273325335388696690875706014911035248845574844738656015154620665284637467974960118941668362323151083976427031145327046398208 (-245423660387599551215149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0290_1 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3856387125628140931604139956625284105879568611045822678238661226463394568960322610322259990915324088253249699703687794189971686558213559900369014163048192721746587327938965432609541562721273767492477040603350208071930268014321847460230248033235072 (-490803446949329581790149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0290_2 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3855409896856684620121278799046808670547463372286289178387730559947414273008770842505646358598571687598253191125633782595875407947034025858210601874013088503327946125799027963914463202912787837621374676175947788081266206106377601988866216257622273 (-490679077059577050640149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0290_3 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3855793854672133465260324366495495956624184652724331166617870734024212581091290917074024692453962231239926228219675381626637315686585326506524203655127696261414469540415781426919150487041026822054937955219439054939536380319677987479483836147929344 (-490727937198613484520447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0290_4 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3855309954780985394400740869054716172934572806295432281050064384389678164677619991875473798066235246211799834431200427187327305041675687566336228582834550035414842785871238824154744110281329633152093147531176370124637332970352408913338337350164608 (-490666353538195984690149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0290_5 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3840830908425545760498077788483186491589070382404606497704625561460074668809607827782177903419429911610108437201790980769665721439570560445852554114081612654974798110364225981466741099846470984200021496435537887100307383483755423133208562858676354 (-244411803227605338540149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0290_6 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3856439896711113095670391126451677698280363590404239696840978253908068767838543691533640358935681512112151141383011265697893197769508709918804995320061716483758121933742249368829731400674772156863800597288316092299942322788891652106519334628593921 (-490810162602916627920447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0290_7 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3853685407670912283029356658797375828140519704000814791389376408846448333696293161632086736872236228362606088059063672623002721798227496989969752478814725237530161478829842504843697769762187356458703424937717454800228024274793683323879201782599937 (-490459596423698428170447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0290_8 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3855799402668517154091373803369137504823505299042207483892640937211261695747931914945084854579739749061973078538464010889239050620987793823039761278353331799360251235126496603353846835599525219736769640019021667723515339661194422164666679513026816 (-98145729473206119965179/22100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0290_9 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3855596913823981775622432481870849588620221822968580453268317721804587289740984371266631390478584626119506439700159048425417968526062854469167016282574105058006396113135627427519358424707977891333321043928624863145174007583044935022501119638081794 (-122675718774368443429011/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0290_10 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3855934013209881082785749230487315312084244508147305419103126345710046027855337968336195482527751198417277079445212448861194591547375031862982907101256611664864966115973267320825336067832493420962986329810751532074135529376545355774507031246901505 (-98149156908996120135179/22100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0290_11 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3855458786946881783023092801880700795640837399398311073846680918741713638303304202474307123945685894372767920145970809808444098112191355010616403611936668213074636042724797320806927383397358447023784352369547466759760110996622304453228547911160065 (-490685295752953451820447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0290_12 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3856193414599479218218195029184702022676769792429383380240141141886208186095990508758238174905036222907584341941746031990874410552956125318734752297647240819655233769338934996032551101908479383205987405482610924980869003022250951044677015408972032 (-122694697647058178179011/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0290_13 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3855986159166501099580457900079543324946541445093241594430321504330876765454626256009524025371913429236299367591674097999313055537361288037439297895351667751275742534440535683891067860097398380791772872340238285068332738172023901622609330536681730 (-122688102825682630091511/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0290_14 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3855313210647407187079372585547095192386970427582695129279714016292279887195811700043058149896272784805902193018346848162537953387081861375427696589791984442170370350549261992047420718684102605141514788073145895353926008778181887614060787119136898 (-490666766466659122025463/110500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0290 : ChartTree 88 8 :=
  .split 2 true
    (.split 0 true
      (.split 1 false
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band2Box0290_0)
            (.leaf leaf_relativeHlawka330Band2Box0290_1))
          (.leaf leaf_relativeHlawka330Band2Box0290_2))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band2Box0290_3)
          (.leaf leaf_relativeHlawka330Band2Box0290_4)))
      (.leaf leaf_relativeHlawka330Band2Box0290_5))
    (.split 0 true
      (.split 1 false
        (.split 2 false
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band2Box0290_6)
            (.leaf leaf_relativeHlawka330Band2Box0290_7))
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0290_8)
              (.leaf leaf_relativeHlawka330Band2Box0290_9))
            (.leaf leaf_relativeHlawka330Band2Box0290_10)))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band2Box0290_11)
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band2Box0290_12)
            (.leaf leaf_relativeHlawka330Band2Box0290_13))))
      (.leaf leaf_relativeHlawka330Band2Box0290_14))

private def supportIndex_relativeHlawka330Band2Box0290 {n : ℕ} (start : ℕ) (h : start+n≤88)
    (j : Fin n) : Fin 88 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0290_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0290.support (supportIndex_relativeHlawka330Band2Box0290 0 (by decide) j)).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0290_through88 : ∀ j : Fin 24, ((model_relativeHlawka330Band2Box0290.support (supportIndex_relativeHlawka330Band2Box0290 64 (by decide) j)).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0290 : ∀ j, ((model_relativeHlawka330Band2Box0290.support j).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0290 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0290_through64 a
    rwa [hEq] at hValid
  by_cases ht88 : j.val<88
  · let a : Fin 24 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0290 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0290_through88 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0290_0_valid : leaf_relativeHlawka330Band2Box0290_0.Valid model_relativeHlawka330Band2Box0290 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0290) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0290_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0290_1_valid : leaf_relativeHlawka330Band2Box0290_1.Valid model_relativeHlawka330Band2Box0290 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0290) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0290_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0290_2_valid : leaf_relativeHlawka330Band2Box0290_2.Valid model_relativeHlawka330Band2Box0290 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0290) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0290_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0290_3_valid : leaf_relativeHlawka330Band2Box0290_3.Valid model_relativeHlawka330Band2Box0290 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0290) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0290_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0290_4_valid : leaf_relativeHlawka330Band2Box0290_4.Valid model_relativeHlawka330Band2Box0290 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0290) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0290_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0290_5_valid : leaf_relativeHlawka330Band2Box0290_5.Valid model_relativeHlawka330Band2Box0290 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0290) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0290_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0290_6_valid : leaf_relativeHlawka330Band2Box0290_6.Valid model_relativeHlawka330Band2Box0290 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0290) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band2Box0290_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0290_7_valid : leaf_relativeHlawka330Band2Box0290_7.Valid model_relativeHlawka330Band2Box0290 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0290) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0290_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0290_8_valid : leaf_relativeHlawka330Band2Box0290_8.Valid model_relativeHlawka330Band2Box0290 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0290) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0290_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0290_9_valid : leaf_relativeHlawka330Band2Box0290_9.Valid model_relativeHlawka330Band2Box0290 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0290) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0290_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0290_10_valid : leaf_relativeHlawka330Band2Box0290_10.Valid model_relativeHlawka330Band2Box0290 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0290) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0290_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0290_11_valid : leaf_relativeHlawka330Band2Box0290_11.Valid model_relativeHlawka330Band2Box0290 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0290) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0290_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0290_12_valid : leaf_relativeHlawka330Band2Box0290_12.Valid model_relativeHlawka330Band2Box0290 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0290) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0290_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0290_13_valid : leaf_relativeHlawka330Band2Box0290_13.Valid model_relativeHlawka330Band2Box0290 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0290) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0290_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0290_14_valid : leaf_relativeHlawka330Band2Box0290_14.Valid model_relativeHlawka330Band2Box0290 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0290) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0290_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0290 : tree_relativeHlawka330Band2Box0290.Valid model_relativeHlawka330Band2Box0290 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0290_0_valid,leaf_relativeHlawka330Band2Box0290_1_valid⟩,leaf_relativeHlawka330Band2Box0290_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0290_3_valid,leaf_relativeHlawka330Band2Box0290_4_valid⟩⟩,leaf_relativeHlawka330Band2Box0290_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0290_6_valid,leaf_relativeHlawka330Band2Box0290_7_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0290_8_valid,leaf_relativeHlawka330Band2Box0290_9_valid⟩,leaf_relativeHlawka330Band2Box0290_10_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0290_11_valid,⟨leaf_relativeHlawka330Band2Box0290_12_valid,leaf_relativeHlawka330Band2Box0290_13_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0290_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0290 (p : ℝ) (hpa : (273/80 : ℝ)≤p) (hpb : p≤(137/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0290.orders model_relativeHlawka330Band2Box0290.signs := by
    simpa only [model_relativeHlawka330Band2Box0290,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0290.orders model_relativeHlawka330Band2Box0290.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0290.orders model_relativeHlawka330Band2Box0290.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0290.caps j).Valid (273/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0290_0_valid
    · exact cap_relativeHlawka330Band2Box0290_1_valid
    · exact cap_relativeHlawka330Band2Box0290_2_valid
    · exact cap_relativeHlawka330Band2Box0290_3_valid
    · exact cap_relativeHlawka330Band2Box0290_4_valid
    · exact cap_relativeHlawka330Band2Box0290_5_valid
    · exact cap_relativeHlawka330Band2Box0290_6_valid
    · exact cap_relativeHlawka330Band2Box0290_7_valid
  have hExtra : model_relativeHlawka330Band2Box0290.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0290.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0290,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0290.signs i (model_relativeHlawka330Band2Box0290.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0290 p (273/80 : ℝ) (137/40:ℚ) (137/97:ℚ) supportGridRelative137d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative137d40n128,support_relativeHlawka330Band2Box0290,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0290 valid_relativeHlawka330Band2Box0290
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (273/80 : ℝ)≤p) (hb : p≤(137/40 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0290 p ha hb X h he ht

#print axioms solution
