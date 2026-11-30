-- Prove2me | solution 1 for Hlawka330.b1r84
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:40:28.385734+00:00
-- url     : https://prove2.me/submissions/e6942a2e-7289-438a-982e-aa08eb753ae1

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

def gridExponentsRelative17d5n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110856949009, 10110856949012), (10222072544842, 10222072544845), (10333645175571, 10333645175574),
  (10445573248784, 10445573248787), (10557855191201, 10557855191204), (10670489448300, 10670489448303), (10783474483958, 10783474483961),
  (10896808780095, 10896808780098), (11010490836334, 11010490836337), (11124519169663, 11124519169666), (11238892314114, 11238892314117),
  (11353608820441, 11353608820444), (11468667255814, 11468667255817), (11584066203516, 11584066203519), (11699804262653, 11699804262656),
  (11815880047862, 11815880047865), (11932292189037, 11932292189040), (12049039331054, 12049039331057), (12166120133507, 12166120133510),
  (12283533270446, 12283533270449), (12401277430131, 12401277430134), (12519351314776, 12519351314779), (12637753640317, 12637753640320),
  (12756483136172, 12756483136175), (12875538545011, 12875538545014), (12994918622537, 12994918622540), (13114622137260, 13114622137263),
  (13234647870290, 13234647870293), (13354994615122, 13354994615125), (13475661177439, 13475661177442), (13596646374905, 13596646374908),
  (13717949036974, 13717949036977), (13839568004700, 13839568004703), (13961502130549, 13961502130552), (14083750278217, 14083750278220),
  (14206311322453, 14206311322456), (14329184148882, 14329184148885), (14452367653838, 14452367653841), (14575860744194, 14575860744197),
  (14699662337201, 14699662337204), (14823771360327, 14823771360330), (14948186751101, 14948186751104), (15072907456961, 15072907456964),
  (15197932435100, 15197932435103), (15323260652325, 15323260652328), (15448891084911, 15448891084914), (15574822718457, 15574822718460),
  (15701054547753, 15701054547756), (15827585576642, 15827585576645), (15954414817891, 15954414817894), (16081541293056, 16081541293059),
  (16208964032359, 16208964032362), (16336682074564, 16336682074567), (16464694466851, 16464694466854), (16593000264700, 16593000264703),
  (16721598531773, 16721598531776), (16850488339798, 16850488339801), (16979668768456, 16979668768459), (17109138905273, 17109138905276),
  (17238897845507, 17238897845510), (17368944692047, 17368944692050), (17499278555305, 17499278555308), (17629898553113, 17629898553116),
  (17760803810627, 17760803810630), (17891993460222, 17891993460225), (18023466641400, 18023466641403), (18155222500695, 18155222500698),
  (18287260191577, 18287260191580), (18419578874362, 18419578874365), (18552177716121, 18552177716124), (18685055890595, 18685055890598),
  (18818212578104, 18818212578107), (18951646965465, 18951646965468), (19085358245907, 19085358245910), (19219345618989, 19219345618992),
  (19353608290521, 19353608290524), (19488145472482, 19488145472485), (19622956382945, 19622956382948), (19758040245997, 19758040246000),
  (19893396291668, 19893396291671), (20029023755855, 20029023755858), (20164921880248, 20164921880251), (20301089912260, 20301089912263),
  (20437527104961, 20437527104964), (20574232716999, 20574232717002), (20711206012543, 20711206012546), (20848446261210, 20848446261213),
  (20985952738001, 20985952738004), (21123724723236, 21123724723239), (21261761502492, 21261761502495), (21400062366541, 21400062366544),
  (21538626611285, 21538626611288), (21677453537699, 21677453537702), (21816542451773, 21816542451776), (21955892664449, 21955892664452),
  (22095503491567, 22095503491570), (22235374253808, 22235374253811), (22375504276636, 22375504276639), (22515892890248, 22515892890251),
  (22656539429515, 22656539429518), (22797443233931, 22797443233934), (22938603647563, 22938603647566), (23080020018997, 23080020019000),
  (23221691701286, 23221691701289), (23363618051905, 23363618051908), (23505798432697, 23505798432700), (23648232209829, 23648232209832),
  (23790918753741, 23790918753744), (23933857439101, 23933857439104), (24077047644757, 24077047644760), (24220488753694, 24220488753697),
  (24364180152990, 24364180152993), (24508121233767, 24508121233770), (24652311391153, 24652311391156), (24796750024236, 24796750024239),
  (24941436536023, 24941436536026), (25086370333397, 25086370333400), (25231550827080, 25231550827083), (25376977431589, 25376977431592),
  (25522649565195, 25522649565198), (25668566649889, 25668566649892), (25814728111340, 25814728111343), (25961133378857, 25961133378860),
  (26107781885352, 26107781885355), (26254673067302, 26254673067305), (26401806364716, 26401806364719), (26549181221096, 26549181221099),
  (26696797083399, 26696797083402)
]

def supportGridRelative17d5n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative17d5n128[i.val]!⟩

theorem supportGridValidRelative17d5n128 : supportGridRelative17d5n128.Valid (17/12:ℚ) (17/12:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (543/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1132976381487/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1556598683317/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6132976381487/5000000000000 : ℝ) ^ (543/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6132976381487/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(543/160:ℚ)) ⟨6132976381487, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13822551446291/10000000000000 : ℝ) ^ (543/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13822551446291/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(543/160:ℚ)) ⟨13822551446291, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (543/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(280323029/227381250:ℚ),(3269356671/1515875000:ℚ),(720403/1000000:ℚ),(1132976381487/5000000000000:ℚ),(1556598683317/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0840_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1063549/100000000:ℚ),(1063549/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0840_0_valid : cap_relativeHlawka330Band1Box0840_0.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0840_0) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0840_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(202963/100000000:ℚ),(1063549/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0840_1_valid : cap_relativeHlawka330Band1Box0840_1.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0840_1) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0840_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1995697070697/2000000000000:ℚ),(384827/20000000:ℚ),(531453/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0840_2_valid : cap_relativeHlawka330Band1Box0840_2.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0840_2) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0840_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(202963/100000000:ℚ),(202963/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0840_3_valid : cap_relativeHlawka330Band1Box0840_3.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0840_3) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0840_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978485348561/10000000000000:ℚ),(384827/20000000:ℚ),(5071/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0840_4_valid : cap_relativeHlawka330Band1Box0840_4.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0840_4) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0840_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978485348561/10000000000000:ℚ),(5071/2500000:ℚ),(384827/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0840_5_valid : cap_relativeHlawka330Band1Box0840_5.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0840_5) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0840_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(622312387981/625000000000:ℚ),(1922973/100000000:ℚ),(1922973/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0840_6_valid : cap_relativeHlawka330Band1Box0840_6.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0840_6) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0840_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1063549/100000000:ℚ),(202963/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0840_7_valid : cap_relativeHlawka330Band1Box0840_7.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0840_7) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0840_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995697070697/2000000000000:ℚ),(531453/50000000:ℚ),(384827/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0840_8_valid : cap_relativeHlawka330Band1Box0840_8.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0840_8) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0840 : ChartReplay 128 67 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative17d5n128 (by decide) (17/12:ℚ) 2003171791547770693895827750693538199934380682106888920608346715870708115880131628758004226958963351420742337072667388403450959535618548860651733733225991303615351913923278297275733948458065333723510290572410709135105140187558418300344969425484402878723283169840791537295980596281903519713804043052846199763053650669435488034813853690146186435829800370191079644442285017185391188169866898423457414389927998481066567013735784593187820039052386960104718651346896623358666444626906523872173016654740584091257479642084528121555999218158211007072862457225406415499820828963250178989497215443831866217698106040783264389464395107479401967573452717825204440164303411747831362711500532049705140188958382129080964818623577793849534512756013588648292321077561057772326920643053794735409073935284793667617691934371446154559215828865231231977216917438481079604743777036441632987486869307113198642859041024008937714907273089446534345553931710958071258639617931652871131373449038333529722614742923717229291509460303948919339426786165632270266344561753999024140938214480653845236105497192666128794315614964796338724102252921930236583291028875544891054682979075098118021353996051555690365267846248230184293371268589125989853409617591921150424481426859732843558126555550637807335030683621935491465676822727546853391674596205910569781068342845802411878410161525913592177854688461771852660358626939230002085197657206630389769958946488248340321270439927771198475245414643647890474217784511490620307959215710759767890040357400292437615767163200300265933751627577832160557775381289126822102666346951197068535168124679040996665246703474705173207539834089309065030718122586938809036363028376831219760128068091860998389899360149642349421709893196634556245998972 j.val
  caps := ![cap_relativeHlawka330Band1Box0840_0,cap_relativeHlawka330Band1Box0840_1,cap_relativeHlawka330Band1Box0840_2,cap_relativeHlawka330Band1Box0840_3,cap_relativeHlawka330Band1Box0840_4,cap_relativeHlawka330Band1Box0840_5,cap_relativeHlawka330Band1Box0840_6,cap_relativeHlawka330Band1Box0840_7,cap_relativeHlawka330Band1Box0840_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0840_0 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3816767789481684424613829609785779155405084576496213572841465501528349151070324819369686004608698783554873236340517810955544424948015305773243139602063008514910155759475671718642236355189802919993221297820035228983932344488543855443911278287130880 (-5331063092191944687022793/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0840_1 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3814795359556121452897408857360387726723875242911538607518774917652760392708580173828379528344436677920340070138940932208096520107265061219137532624235651025176876657141648792359735956090032498909767474607347270994591505702773297402452919343911168 (-5328308107011985113892793/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0840_2 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3817440529625326481444296629145976348641721884102950374627226666235780238594062830904492490878006152935051989542137349049209576904409040149613813917833748730404943026189090066683752749607082581035794920090914519792390484249793570772530057492828417 (-5332002692580181303200873/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0840_3 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3816640810691214848125731252102454915027915992904576682062603358645635677816839642086350887625671975911031838821294301727499206210946796782851360322556889849457830267328006995403657614666813216103817683481938768360287460932369744168578103888843009 (-5330885658515217335507207/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0840_4 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3816487107749150093324785245932205225298717197802695093892246084725662336061558084731364928729894148227889052963574019556767285969346406843697258163317033764901599080988781640595203288645125101578602492876268485445519952152103510758397772140122371 (-5330670939167847802257207/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0840_5 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3812515732121880652211278875965440929979693886133386792729940705706685660336919136310652028801347095052620086134847264617230382682013408811697805287494655616302522103587314289725067488380194533032714540505425746377696379307405356823630212622053506 (-5325123982677935536312793/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0840_6 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3817321000257231222708294901680656776359769970795170463931217117477280406228778908939250387928720793884555465026244128433974461694266781075494462003650445629399506992601690505977443298915598045711915890318943376372952972312984031930138679755649152 (-1066367138893055524359279/242540000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0840_7 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3817289170907086723142322873375256335613945932065336341300680453773244218943379381801524005337484559322605198060978069834889658247709765163772894992211779311778332611222433642049368867175432608193548898128616373676316355475025043906081931291529475 (-5331791335677979918757271/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0840_8 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3814929266830337201507148682977937959219712473142259595851303522354843063364846419980968589034491336674511110894632821853032791066637088018712081079843146263710223947332254667067620557723169144014466995514923016826039719245834764592752559344595072 (-2664247501917441378047239/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0840_9 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3817493170473643033079776570191978123466484781505246030663460682623683784759919925476119937492494960044247672626554090070823764102391012316873687464434962565663974499887026176561505797807875938142585993921341666605221580449533431027916900826091783 (-2666038053951848646959337/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0840_10 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3817240931990174256070751126184478009853169606024377398545577904266668386652081512475133464408768263180143648026245169828451196309513743808296358973092290850993024671433319532004228033047149392803632276539262101234451232813715461308903251978436738 (-533172381568740950451279/121270000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0840 : ChartTree 67 9 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band1Box0840_0)
      (.leaf leaf_relativeHlawka330Band1Box0840_1))
    (.split 1 false
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band1Box0840_2)
            (.leaf leaf_relativeHlawka330Band1Box0840_3))
          (.split 0 true
            (.leaf leaf_relativeHlawka330Band1Box0840_4)
            (.leaf leaf_relativeHlawka330Band1Box0840_5)))
        (.leaf leaf_relativeHlawka330Band1Box0840_6))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0840_7)
            (.leaf leaf_relativeHlawka330Band1Box0840_8))
          (.leaf leaf_relativeHlawka330Band1Box0840_9))
        (.leaf leaf_relativeHlawka330Band1Box0840_10)))

private def supportIndex_relativeHlawka330Band1Box0840 {n : ℕ} (start : ℕ) (h : start+n≤67)
    (j : Fin n) : Fin 67 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0840_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0840.support (supportIndex_relativeHlawka330Band1Box0840 0 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0840_through67 : ∀ j : Fin 3, ((model_relativeHlawka330Band1Box0840.support (supportIndex_relativeHlawka330Band1Box0840 64 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0840 : ∀ j, ((model_relativeHlawka330Band1Box0840.support j).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0840 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0840_through64 a
    rwa [hEq] at hValid
  by_cases ht67 : j.val<67
  · let a : Fin 3 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0840 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0840_through67 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0840_0_valid : leaf_relativeHlawka330Band1Box0840_0.Valid model_relativeHlawka330Band1Box0840 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0840) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0840_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0840_1_valid : leaf_relativeHlawka330Band1Box0840_1.Valid model_relativeHlawka330Band1Box0840 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0840) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0840_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0840_2_valid : leaf_relativeHlawka330Band1Box0840_2.Valid model_relativeHlawka330Band1Box0840 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0840) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band1Box0840_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0840_3_valid : leaf_relativeHlawka330Band1Box0840_3.Valid model_relativeHlawka330Band1Box0840 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0840) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0840_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0840_4_valid : leaf_relativeHlawka330Band1Box0840_4.Valid model_relativeHlawka330Band1Box0840 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0840) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_relativeHlawka330Band1Box0840_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0840_5_valid : leaf_relativeHlawka330Band1Box0840_5.Valid model_relativeHlawka330Band1Box0840 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0840) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0840_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0840_6_valid : leaf_relativeHlawka330Band1Box0840_6.Valid model_relativeHlawka330Band1Box0840 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0840) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0840_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0840_7_valid : leaf_relativeHlawka330Band1Box0840_7.Valid model_relativeHlawka330Band1Box0840 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0840) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0840_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0840_8_valid : leaf_relativeHlawka330Band1Box0840_8.Valid model_relativeHlawka330Band1Box0840 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0840) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0840_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0840_9_valid : leaf_relativeHlawka330Band1Box0840_9.Valid model_relativeHlawka330Band1Box0840 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0840) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0840_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0840_10_valid : leaf_relativeHlawka330Band1Box0840_10.Valid model_relativeHlawka330Band1Box0840 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0840) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0840_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0840 : tree_relativeHlawka330Band1Box0840.Valid model_relativeHlawka330Band1Box0840 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band1Box0840_0_valid,leaf_relativeHlawka330Band1Box0840_1_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0840_2_valid,leaf_relativeHlawka330Band1Box0840_3_valid⟩,⟨leaf_relativeHlawka330Band1Box0840_4_valid,leaf_relativeHlawka330Band1Box0840_5_valid⟩⟩,leaf_relativeHlawka330Band1Box0840_6_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0840_7_valid,leaf_relativeHlawka330Band1Box0840_8_valid⟩,leaf_relativeHlawka330Band1Box0840_9_valid⟩,leaf_relativeHlawka330Band1Box0840_10_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0840 (p : ℝ) (hpa : (543/160 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (280323029/227381250 : ℝ) (3269356671/1515875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0840.orders model_relativeHlawka330Band1Box0840.signs := by
    simpa only [model_relativeHlawka330Band1Box0840,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0840.orders model_relativeHlawka330Band1Box0840.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0840.orders model_relativeHlawka330Band1Box0840.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0840.caps j).Valid (543/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0840_0_valid
    · exact cap_relativeHlawka330Band1Box0840_1_valid
    · exact cap_relativeHlawka330Band1Box0840_2_valid
    · exact cap_relativeHlawka330Band1Box0840_3_valid
    · exact cap_relativeHlawka330Band1Box0840_4_valid
    · exact cap_relativeHlawka330Band1Box0840_5_valid
    · exact cap_relativeHlawka330Band1Box0840_6_valid
    · exact cap_relativeHlawka330Band1Box0840_7_valid
    · exact cap_relativeHlawka330Band1Box0840_8_valid
  have hExtra : model_relativeHlawka330Band1Box0840.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0840.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0840,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0840.signs i (model_relativeHlawka330Band1Box0840.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0840 p (543/160 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridRelative17d5n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative17d5n128,support_relativeHlawka330Band1Box0840,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0840 valid_relativeHlawka330Band1Box0840
private def cap_relativeHlawka330Band1Box0841_6 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4993769881841/5000000000000:ℚ),(599891/50000000:ℚ),(5071/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0841_6_valid : cap_relativeHlawka330Band1Box0841_6.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0841_6) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(34099504403/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34099504403/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0841_7 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(996037654927/1000000000000:ℚ),(2648487/100000000:ℚ),(50619/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0841_7_valid : cap_relativeHlawka330Band1Box0841_7.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0841_7) (p:=(543/160:ℚ)) (caps:=![⟨(34099504403/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34099504403/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0841_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9978485350997/10000000000000:ℚ),(384827/20000000:ℚ),(2413/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0841_9_valid : cap_relativeHlawka330Band1Box0841_9.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0841_9) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(32777649/400000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(32777649/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0841_10 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4992743866831/5000000000000:ℚ),(1199713/100000000:ℚ),(367071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0841_10_valid : cap_relativeHlawka330Band1Box0841_10.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0841_10) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(32777649/400000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(34099504403/10000000000000:ℚ),(32777649/400000000000:ℚ)⟩,⟨(34099504403/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0841_11 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(995833018677/1000000000000:ℚ),(529667/20000000:ℚ),(366413/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0841_11_valid : cap_relativeHlawka330Band1Box0841_11.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0841_11) (p:=(543/160:ℚ)) (caps:=![⟨(34099504403/10000000000000:ℚ),(32777649/400000000000:ℚ)⟩,⟨(34099504403/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(32777649/400000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0841_12 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1247054231047/1250000000000:ℚ),(240503/12500000:ℚ),(367071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0841_12_valid : cap_relativeHlawka330Band1Box0841_12.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0841_12) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(32777649/400000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(32777649/400000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0841 : ChartReplay 128 155 15 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative17d5n128 (by decide) (17/12:ℚ) 30638631088086073672435238890740279517574098631247702518896801354139174325062425329038342991839149118388036481756939073137762780087187547841297788283847535923689377309219145715538895619534855888437486302017273517045776049616975953541759895931779927417797790885347814295742673207037512730063353928886374066814781130277628113633675666410499867513643505677591487780582421450288182627016841352139601644318291940076029417652176192412720102591271343152677791097792513408423342503740495055430657218332696517069356161003786068790208946178738298929646201228697164370538568913657420989922915008660164346514794533297809261491573177167617814953049291441617302242128794410092732858694532764096306286878459928949541275922817053198686821146014901324976034892283164849980003773939295010094512916376775579447649525318990066509334311144675599373757099261985045814418290653030488639708527016969966321933386094444608002208942471069657916488207099210428657867695117446897344650423534031809709856090974905839658812582376755449262629754949752555286998174225823056563981584731049985124571428293286669682378333360734241147324441875916159920543655917546065787740411600566797592105679029392917904135089949829997273132045441291148872736371910291878969992393760991171313426099607434933836252477187721719209401601077356142921076832830802672494511466827688403400516967859489385462120230692761009847693650630560051258917384841277888760448875725272322098509153329645265126325229086132558441722081243232158904129040194625353825636629679725021112820863026808971340279876948040728779229469424912375653751348095224855071739051622326760201405014401608665676605505283737747972353078755830625482578219124420826738424546361431603650842253947059422404018844232091599568025463874383192466683779207357604242814153037992917473822064986444248527083266887096386715273456847932259551362385290048004789328014987206801044086290535913280099272772420061416883977289016974698665051455984074780057594930383189783337163943048101970886390588382294315761852927593413534803771499716970837263530041009338354713388891049704519411496422465417820006254093944119133311277140897302304329184974173896510212890667055137932389965968462912493890781225576935904970707593615453685648371121017551390816186596035833573436961205468293825671996593806788897558433253812094304162477197588591434248222997388620623022976366218270382901410494751444030490957067048462062750486097426531285658522034976701016515101884845077822021408911408196110903884194563878721270478336826316768430341115452514157069746103566508248327171156771312572069083894108928102247728661201044401086051824465570035044734478500086673473203196744203715882362401695783888283892926082471823719846075449005248044931936824567005419852572269183118456388465062840658358138337223604707467693467934857453941388612514562620650476542474609257521389045537088059466813301357737637498723209087970415065609432754982485915031295262993347799283653607151082337759613785115100982919321385784549718405891898699487719688177418124508716034628598758778190017324933336166324552768391547516623807604910323218440300963005449306338843674158477773812261785184184806524831768539521618675323121020412358566721844241715534070817346862984453013584162379975607000928030780166372791401354116959050360571049804775023585660412346619752796459098341476609691886424146605112008600442077939008638905495020882853680665057499105279811958533954304561461696614368486418151936102436849499980171888623858299535040702459506957976893650389988716491984781315932355011384578479497375473212350164689133489232522514790852285674935939039383058345787511820478624386932145881682650891084777514742212433552822696260747123941938106889771990263345180306079675435405556698825113188055569877175489673342933782013308591835656755186077823129482337455644576383192813619920690290312903223177036866611342322581863838333780866824322491218628699532652420814644782520890831434344138479888197380362503326158467923890529366848473886068533121128900751430115627824353289428732734703357294496412 j.val
  caps := ![cap_relativeHlawka330Band1Box0840_1,cap_relativeHlawka330Band1Box0840_7,cap_relativeHlawka330Band1Box0840_2,cap_relativeHlawka330Band1Box0840_0,cap_relativeHlawka330Band1Box0840_8,cap_relativeHlawka330Band1Box0840_3,cap_relativeHlawka330Band1Box0841_6,cap_relativeHlawka330Band1Box0841_7,cap_relativeHlawka330Band1Box0840_4,cap_relativeHlawka330Band1Box0841_9,cap_relativeHlawka330Band1Box0841_10,cap_relativeHlawka330Band1Box0841_11,cap_relativeHlawka330Band1Box0841_12,cap_relativeHlawka330Band1Box0840_6,cap_relativeHlawka330Band1Box0840_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0841_0 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3817275366033455777058459502111341296954756299276825715121107426082781988955083531229177678633408677809989628866067456858433169113662169084324114645970181790188299882426233048563869664265501245439971335876961499547534124871246696382755613690827008 (-5331771981706462257217207/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_1 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3808467309671592452582162744706866544073900053981317895367636133085090871726209551224893710512081506748124888440049016417615538900101403493707891169336951908548089760278146713624889652051367047933505362626739377268643867635918345914908876674089088 (-1063893875337642569784721/242540000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_2 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3814950312750891774232895470340006285799781996831968881790794185460685071944011579588643590526113987335063268233280136344474652923094204506921060605468411445393483399740593888741810530489271216939196769210176974661750521629024088078536315646513411 (-5328524472580819440057207/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_3 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3817485252206503306214658042797142005272992315338530586626384584332871768552532884725807382542971751480619172431388778055080749654978941271777185923094216179039627669937915388775318797608811120114227578899204455511398762709026419178706180511109381 (-5332065048111859813852793/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_4 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3815692962858353179197829101593574707837424735707737285117448910591382184790556475571735053331829806610577510155753185880107336291183866726276376655648693810701854249257319274960176822567511726038954501575930943253853924882046104720729907425186053 (-5329561715386806330087207/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_5 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3814184663203022111030147838286898186795072598179898412058878732618402802599394946803701369752199808874508415879618960025258987487421512357790521712744229749947544768100136120169229574171369581888548111978130460326548570622763243285652952027316352 (-5327454968995357517070873/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_6 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3817554302621588088825663975317320064017133356597738823598553354368996470483153671446442226980356351352180988583499132750615441294622895490966564496056854170761670521504684453367113951261116868424997553403290872794937532215641944181850965288423685 (-5332161504651878738004621/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_7 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3816511539770783517625013202057647267819893481724845672941878806214735240930184578948882659228948737200015026697617554982079314214991210372411524500225518604774123716540588993214225713477651937338585234176459771939722012450816829391294629797957893 (-41646133352188491458643/9474218750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_8 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3817596837260528559504959295597000778703884925813908409083157062107756882716043455101652157387129920449607734746838927434686030156318731340739789776538551644683381525311155845777342035082544011612580136181500221813580441151087858955949181689401605 (-2666110477214319708096913/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_9 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3816353695366630044723795346636343732472642565452433831053301307248076487366283505582991167718119924560411376955437711326692668265557336394571415017261245095097488577908901632793765262436251813689796295668533460691562522491469745969728226854179077 (-5330484634885702721034771/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_10 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3817060114192544852766526125917895514664962541453906093536521959570051659716815884001000576042520409917053065245415009940251076614671335125053993294309802547791168839910935212903950504648572381108996469928995465907948744581426208589205696071078149 (-5331471227126171605462793/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_11 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3815241491396770501680167512008734666278242940331043187797668693495452812362484593962591540515681704104284549386983133512517835512814072233988862130827042010022056219134430568542759984708748966071655302262361514020682735426229043450162143743221888 (-5328931171397852182179127/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_12 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3817236582152633966408344299294920690724899496838945189710749179333968414848737996343803751646935192159505111230040815271199428213324080867943036146047041481489650644053314523776441102542641766233738399490714983931867346042514154735664156883816705 (-333232361623317327077183/75793750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_13 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3816407690655378007065542802531345010238441881414243993617822851425630281589926903058795622365414186707748453261193995488790315683364510813492215817589719560128448596356483245158398074444517306717736600759286116860173604363102534926955457402900741 (-1066112009972558561480427/242540000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_14 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3813239628438749388623668784876486261549031217041856906426130771561966690843620071614486249901235737501130508590975070936260245137779141265279595864001965505675971008737192477477444593886914729828984298562962805027855809692717413762274342304559232 (-5326135072583317578505801/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_15 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3816389431756481056509395840167170559189067003766660095790605474479175354335239751898694828788001990086298321639058087162969723957233892225179816769237150038938504121829461122815692361807569795331815280346860460967693122247150814031221650072621186 (-2665267230581076116877239/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_16 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3815612451793462315073664418667704994862673558121748829794064746289982354722299857748375545752888536998413435094308019105434508317809337389127020783296132712084766874775825853815916429657326913398421814754702263782703062680025440613696524330852482 (-1065889864098416635582721/242540000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_17 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3816849837315526947464234738113433218691928637829667527495311269605970008315596546991216572457594686952215876747910351802792635682825178889375667999046717165552137702357515466167693261742668389013556856917236518900327443191146644639011123447992576 (-5331177652865836109365461/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_18 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3817381194715646986020981861600731508976774885049526219057478759095961155890462687177166318085086075334769714607146020553761264463126290755054745465984319623384354866718207605748431918954098039488306883056491820632629551907341258921511507039883520 (-5331919680723146982857207/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_19 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3815679965439595462579388814724523255534685985876827957345321016971760178438137738307257710151693140429988340306093284667652636335672244443173997460770008326718336874777187851863461182528097157524964040398862202838550623035664492688672095789650176 (-333096474014602178007183/75793750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_20 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3816182124229640229595495612905081467349239068724152761193163984453478047276205216879852286480126842167137268011379950903550781477197289240589209989953908169420318883118333005307985157826190295349610852993770719503279261343582801809801453723980032 (-66628061125243094403/15158750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_21 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3816546442658830212343140092047146606899216173545110153062106983842830063908958768851265740915438789162476263467516050926396114979316502232664734149143462881519452944060191761406233462101582733667905547093058256242890974331237243571191337930121344 (-2665376882701823232812761/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0841_22 : ReplayLeaf 155 15 := (decodeReplayLeaf 16 3815497741107671858717087133819718389391870062799403436123940268706664369764668071996585453743915428667588832228826534402871237536762671167588673311241285059028958082635355885743411698894601766645891324770939464924130165283558043020850108261654656 (-1065857824844033070524721/242540000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0841 : ChartTree 155 15 :=
  .split 2 false
    (.split 1 true
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0841_0)
        (.leaf leaf_relativeHlawka330Band1Box0841_1))
      (.leaf leaf_relativeHlawka330Band1Box0841_2))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band1Box0841_3)
                (.leaf leaf_relativeHlawka330Band1Box0841_4))
              (.leaf leaf_relativeHlawka330Band1Box0841_5))
            (.split 0 false
              (.split 2 true
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0841_6)
                  (.leaf leaf_relativeHlawka330Band1Box0841_7))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band1Box0841_8)
                    (.leaf leaf_relativeHlawka330Band1Box0841_9))
                  (.leaf leaf_relativeHlawka330Band1Box0841_10)))
              (.leaf leaf_relativeHlawka330Band1Box0841_11)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0841_12)
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0841_13)
              (.leaf leaf_relativeHlawka330Band1Box0841_14))))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0841_15)
          (.leaf leaf_relativeHlawka330Band1Box0841_16)))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0841_17)
            (.leaf leaf_relativeHlawka330Band1Box0841_18))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0841_19)
            (.leaf leaf_relativeHlawka330Band1Box0841_20)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0841_21)
          (.leaf leaf_relativeHlawka330Band1Box0841_22))))

private def supportIndex_relativeHlawka330Band1Box0841 {n : ℕ} (start : ℕ) (h : start+n≤155)
    (j : Fin n) : Fin 155 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0841_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0841.support (supportIndex_relativeHlawka330Band1Box0841 0 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0841_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0841.support (supportIndex_relativeHlawka330Band1Box0841 64 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0841_through155 : ∀ j : Fin 27, ((model_relativeHlawka330Band1Box0841.support (supportIndex_relativeHlawka330Band1Box0841 128 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0841 : ∀ j, ((model_relativeHlawka330Band1Box0841.support j).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0841 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0841_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0841 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0841_through128 a
    rwa [hEq] at hValid
  by_cases ht155 : j.val<155
  · let a : Fin 27 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0841 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0841_through155 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0841_0_valid : leaf_relativeHlawka330Band1Box0841_0.Valid model_relativeHlawka330Band1Box0841 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0841_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_1_valid : leaf_relativeHlawka330Band1Box0841_1.Valid model_relativeHlawka330Band1Box0841 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0841_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_2_valid : leaf_relativeHlawka330Band1Box0841_2.Valid model_relativeHlawka330Band1Box0841 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0841_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_3_valid : leaf_relativeHlawka330Band1Box0841_3.Valid model_relativeHlawka330Band1Box0841 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0841_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_4_valid : leaf_relativeHlawka330Band1Box0841_4.Valid model_relativeHlawka330Band1Box0841 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0841_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_5_valid : leaf_relativeHlawka330Band1Box0841_5.Valid model_relativeHlawka330Band1Box0841 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0841_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_6_valid : leaf_relativeHlawka330Band1Box0841_6.Valid model_relativeHlawka330Band1Box0841 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0841_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_7_valid : leaf_relativeHlawka330Band1Box0841_7.Valid model_relativeHlawka330Band1Box0841 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0841_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_8_valid : leaf_relativeHlawka330Band1Box0841_8.Valid model_relativeHlawka330Band1Box0841 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0841_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_9_valid : leaf_relativeHlawka330Band1Box0841_9.Valid model_relativeHlawka330Band1Box0841 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0841_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_10_valid : leaf_relativeHlawka330Band1Box0841_10.Valid model_relativeHlawka330Band1Box0841 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0841_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_11_valid : leaf_relativeHlawka330Band1Box0841_11.Valid model_relativeHlawka330Band1Box0841 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0841_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_12_valid : leaf_relativeHlawka330Band1Box0841_12.Valid model_relativeHlawka330Band1Box0841 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0841_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_13_valid : leaf_relativeHlawka330Band1Box0841_13.Valid model_relativeHlawka330Band1Box0841 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0841_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_14_valid : leaf_relativeHlawka330Band1Box0841_14.Valid model_relativeHlawka330Band1Box0841 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0841_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_15_valid : leaf_relativeHlawka330Band1Box0841_15.Valid model_relativeHlawka330Band1Box0841 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka330Band1Box0841_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_16_valid : leaf_relativeHlawka330Band1Box0841_16.Valid model_relativeHlawka330Band1Box0841 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0841_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_17_valid : leaf_relativeHlawka330Band1Box0841_17.Valid model_relativeHlawka330Band1Box0841 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0841_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_18_valid : leaf_relativeHlawka330Band1Box0841_18.Valid model_relativeHlawka330Band1Box0841 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0841_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_19_valid : leaf_relativeHlawka330Band1Box0841_19.Valid model_relativeHlawka330Band1Box0841 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0841_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_20_valid : leaf_relativeHlawka330Band1Box0841_20.Valid model_relativeHlawka330Band1Box0841 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0841_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_21_valid : leaf_relativeHlawka330Band1Box0841_21.Valid model_relativeHlawka330Band1Box0841 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band1Box0841_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0841_22_valid : leaf_relativeHlawka330Band1Box0841_22.Valid model_relativeHlawka330Band1Box0841 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0841) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0841_22 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0841 : tree_relativeHlawka330Band1Box0841.Valid model_relativeHlawka330Band1Box0841 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band1Box0841_0_valid,leaf_relativeHlawka330Band1Box0841_1_valid⟩,leaf_relativeHlawka330Band1Box0841_2_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0841_3_valid,leaf_relativeHlawka330Band1Box0841_4_valid⟩,leaf_relativeHlawka330Band1Box0841_5_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0841_6_valid,leaf_relativeHlawka330Band1Box0841_7_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0841_8_valid,leaf_relativeHlawka330Band1Box0841_9_valid⟩,leaf_relativeHlawka330Band1Box0841_10_valid⟩⟩,leaf_relativeHlawka330Band1Box0841_11_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0841_12_valid,⟨leaf_relativeHlawka330Band1Box0841_13_valid,leaf_relativeHlawka330Band1Box0841_14_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band1Box0841_15_valid,leaf_relativeHlawka330Band1Box0841_16_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0841_17_valid,leaf_relativeHlawka330Band1Box0841_18_valid⟩,⟨leaf_relativeHlawka330Band1Box0841_19_valid,leaf_relativeHlawka330Band1Box0841_20_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0841_21_valid,leaf_relativeHlawka330Band1Box0841_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0841 (p : ℝ) (hpa : (543/160 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (280323029/227381250 : ℝ) (3269356671/1515875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0841.orders model_relativeHlawka330Band1Box0841.signs := by
    simpa only [model_relativeHlawka330Band1Box0841,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0841.orders model_relativeHlawka330Band1Box0841.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0841.orders model_relativeHlawka330Band1Box0841.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0841.caps j).Valid (543/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0840_1_valid
    · exact cap_relativeHlawka330Band1Box0840_7_valid
    · exact cap_relativeHlawka330Band1Box0840_2_valid
    · exact cap_relativeHlawka330Band1Box0840_0_valid
    · exact cap_relativeHlawka330Band1Box0840_8_valid
    · exact cap_relativeHlawka330Band1Box0840_3_valid
    · exact cap_relativeHlawka330Band1Box0841_6_valid
    · exact cap_relativeHlawka330Band1Box0841_7_valid
    · exact cap_relativeHlawka330Band1Box0840_4_valid
    · exact cap_relativeHlawka330Band1Box0841_9_valid
    · exact cap_relativeHlawka330Band1Box0841_10_valid
    · exact cap_relativeHlawka330Band1Box0841_11_valid
    · exact cap_relativeHlawka330Band1Box0841_12_valid
    · exact cap_relativeHlawka330Band1Box0840_6_valid
    · exact cap_relativeHlawka330Band1Box0840_5_valid
  have hExtra : model_relativeHlawka330Band1Box0841.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0841.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0841,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0841.signs i (model_relativeHlawka330Band1Box0841.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0841 p (543/160 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridRelative17d5n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative17d5n128,support_relativeHlawka330Band1Box0841,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0841 valid_relativeHlawka330Band1Box0841
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (543/160 : ℝ)≤p) (hb : p≤(17/5 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (280323029/227381250 : ℝ) (3269356671/1515875000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0840 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0841 p ha hb X h he ht

#print axioms solution
