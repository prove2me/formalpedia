-- Prove2me | solution 1 for Hlawka330.b1r86
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:40:33.905214+00:00
-- url     : https://prove2.me/submissions/2e4eab0a-a9ea-42be-a0ee-70514c13e04c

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
private def cap_relativeHlawka330Band1Box0860_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(202963/100000000:ℚ),(202963/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0860_0_valid : cap_relativeHlawka330Band1Box0860_0.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0860_0) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0860_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1063549/100000000:ℚ),(202963/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0860_1_valid : cap_relativeHlawka330Band1Box0860_1.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0860_1) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0860_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978485348561/10000000000000:ℚ),(384827/20000000:ℚ),(5071/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0860_2_valid : cap_relativeHlawka330Band1Box0860_2.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0860_2) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0860_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995697070697/2000000000000:ℚ),(531453/50000000:ℚ),(384827/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0860_3_valid : cap_relativeHlawka330Band1Box0860_3.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0860_3) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0860_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978485348561/10000000000000:ℚ),(5071/2500000:ℚ),(384827/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0860_4_valid : cap_relativeHlawka330Band1Box0860_4.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0860_4) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0860_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(622312387981/625000000000:ℚ),(1922973/100000000:ℚ),(1922973/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0860_5_valid : cap_relativeHlawka330Band1Box0860_5.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0860_5) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0860_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1063549/100000000:ℚ),(1063549/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0860_6_valid : cap_relativeHlawka330Band1Box0860_6.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0860_6) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0860_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(202963/100000000:ℚ),(1063549/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0860_7_valid : cap_relativeHlawka330Band1Box0860_7.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0860_7) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0860_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1995697070697/2000000000000:ℚ),(384827/20000000:ℚ),(531453/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0860_8_valid : cap_relativeHlawka330Band1Box0860_8.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0860_8) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0860 : ChartReplay 128 112 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative17d5n128 (by decide) (17/12:ℚ) 18721514584752314700317021194652577693813505963489386843326467389449454049641343259713979139399437786472730781463411465822541933217406871514199845160377658180458074141705396457225347604161116183091837885686380585308733954651294269177685086361773002653179356392379968797367113210267989315232761688121929603028955580188696836372922255923299672668940592508846383301583285137080914915988149061455573859702843209492613850617075379507729539453953605601706650773300569368252880250722520984509927216341841534190096857004096214474719527920235346664562825363792444884513087943643721131565930542830151251322700595609800768319776470241204858493712750233140454558948685845704359174859711814164770415636768437194978170039393427370564679063539218429693110769043585970232975342958328329958341657318539784277574408216957235810032414010884879992232608058505899061833066860100612904031000674839380815777993290494437109516580668732467886365612876879947247219057408847891007243607942434230633215922553244469113623048520843814671493693591951649584551152851128267526471681634079216879840721756290863210957450463853255975358902626467989693199733798998036011824010769388049604419155529990874301251214726106648090591221979138415485956334862902041048096911811053798943800557539092409017557334878808685038487305015223694822147557185893182021950034261758069653169854035283241978360675104526438551753050471914108286673346140904982355169917994048587086444787133330115750097460429032242194154279315127089299054902752152896985935675984200589032318826951386024394577278175645838995930250030275331347284179195781999941645479174897748558568985315814587294594999764998261084344104966969557117374282398488575463884619865937594549834258704833409741835977943610197486935991992573130321078966209046817157576374654326309340556035450411636889595166574582994706050882962618363011556762653915237401883593014790050842535034198135671905512864593496970160623285573788422833483660824180644245357081366898012335629516618931401983311372282817440597861486329982484135071793031576336928323695045520623428102119695596171927053009693266559359738770041681658154472954214557737609877940864846014404066702763018812904317474875175443133320452916572608585900270063913894487013840755940672280632270591790576430862302907663924589875288173998680699382527496421981083040023141351270780197175722070921492888685256970246747452352022481351443785533127117151136041095108270093931813238797983037341339178524062861799635995685170145449003553138227199692861424322864198483574943303345345483184576883072694112920650797758774252303403233631885489737581383214542862561044243393961670828456533496931880544839516417274407443970529810796564951238855229211868133598293566489115796327332182349125669571268991184523957002575761056266254598334934921025773551303023187090574388745992757554072458640634502956404643517615444174753176652099065292499131381555093225878670625836215576944 j.val
  caps := ![cap_relativeHlawka330Band1Box0860_0,cap_relativeHlawka330Band1Box0860_1,cap_relativeHlawka330Band1Box0860_2,cap_relativeHlawka330Band1Box0860_3,cap_relativeHlawka330Band1Box0860_4,cap_relativeHlawka330Band1Box0860_5,cap_relativeHlawka330Band1Box0860_6,cap_relativeHlawka330Band1Box0860_7,cap_relativeHlawka330Band1Box0860_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0860_0 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3817317796484671579333843903281293467780609654361045004111959359140596552808506514826071093115653945479833072233748400523354521335076512185595061638592260516413698917654493509046006417093870614945730042054631183333475089301853020114857132096229632 (-2665915633856870954072207/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0860_1 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3817153648723124323893252770595202898009804848917875043317489471316962981886914111797599608884784612001711934042602097064966844328532471359453132690281021614051026824372025011663770716449552869602750275166182456309515833231246208034996277023609090 (-533160197712412119003/121270000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0860_2 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3817290916051488706871751394883918476991947522551086578213418089935435846787316821981844031977728927039183199103866774779373977266573532537525220849546913646207074662369222479283131587730421807279270703207295028627333192306799128187996578375799040 (-5331793645221211684209127/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0860_3 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3817142995528191293353450837250283077456027552391145386972205743601310897855951465928321210835065902663996418290697568526650358308777804403150686045638288714681792230976914916159480635798080209743728639451392613229979134680072019444574674824204546 (-5331587134276461788589127/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0860_4 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3810442682900402141015679891855495434225278265214196698602691810152645689864209871396370342535449559537425402315704868653511491588725651803366857523697303026433973428767726273406950400199871861389264659353669623538160902127493764450689258382209154 (-5322228390347762229002793/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0860_5 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3817125778506549773173429583068651165899310497449159991570840041546913403986483956436119779084075540099197723604441997182593871595593429818101943734865003685145748692604106759767502775342252194300936452128813145120058281397986189205865993205977345 (-5331563030009548837602793/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0860_6 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3817125153380196634445766639352663293540721660563173322542861763024297378036753884861785622024611999802207957815745147636088812638756654615653297899279716420846580892131313370205476247719774213256120020616744002278879299786606461454060382451929345 (-5331562148922611338030873/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0860_7 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3816203456666438951105991800048103045463677651285004660149921310197131659101598762874163019313976205935464657368569631361986778904755959477858281240765235220112552121322996220902978598581853625172918634525991005136485072908104769078750895802683648 (-2665137386536728815242793/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0860_8 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3816265734879364923166537458124856778307015908090636507091828406266472566652840115403341292491632542181473769705252959410364602853950849930790254384353767909100523019828575049449286822116289011819832342754985666308461718930660006335715031521693954 (-533036173276372614789/121270000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0860_9 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3816379846485733818396584978489007870869201323996344721769048933592731825948330769769946126685271992463558824387429993724576058199547558021458570658718312076556684268388000372849408855003710230078312281771787513758538932357943884204305357319966976 (-83289392599309643278673/18948437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0860_10 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3816428997045245021767379057564402143364277183573342905794734881005582191954881881242144428746368349143908768511143818200445985183859666171724790263989102183540615036036285520006559482435841022194588596326543334612566511866226101836206384662974722 (-5330589748237033705605801/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0860_11 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3814791817173453457299010427617783109904442396650333537153164080250214714839058326745986951981904543341984247266573898160202745458784282056216511472914366822594950770027867364961438381265076045029455649127038208201758993421716001139917714242113666 (-5328303055501759896174417/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0860_12 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3817230825780799052235094003090626119080180424568016986232279398950542938768435793307167866995013640338898313577606836214396751186361277695074168912181452178850667333461552120074446519319118036638002472821269763257523897869410466114145460958793990 (-1066341955315148225069279/242540000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0860_13 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3814881991649885947336195208705443029926175669786001989085850350258393872543225356006726980382341111456074244990517373018892708498293285123617349721924180573836342793409776964249881084458987375925492931305574762207232405122582843965071504128086273 (-1332107236541864694040683/303175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0860_14 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3816375288272742572353315076708583665525182549783190778375001523208958989338755599573660789675364967616890519452781786759350632576732686233761297162712462208408128774935598524859359575298754451836948972598061627344582199724622620407732481438257409 (-5330514728540851248498533/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0860_15 : ReplayLeaf 112 9 := (decodeReplayLeaf 16 3813188602500179185172633379832020410880990916734838706171684688753114135651751117130041802899004691373861221033768207143328718236541782211538229240572530899622419159148902653571381742066512199293854099174396642047582863683739294791044395927212162 (-1065212758811833161084721/242540000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0860 : ChartTree 112 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0860_0)
            (.leaf leaf_relativeHlawka330Band1Box0860_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0860_2)
            (.leaf leaf_relativeHlawka330Band1Box0860_3)))
        (.leaf leaf_relativeHlawka330Band1Box0860_4))
      (.split 0 true
        (.split 2 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0860_5)
            (.leaf leaf_relativeHlawka330Band1Box0860_6))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0860_7)
              (.leaf leaf_relativeHlawka330Band1Box0860_8))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0860_9)
              (.leaf leaf_relativeHlawka330Band1Box0860_10))))
        (.leaf leaf_relativeHlawka330Band1Box0860_11)))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band1Box0860_12)
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0860_13)
          (.leaf leaf_relativeHlawka330Band1Box0860_14))
        (.leaf leaf_relativeHlawka330Band1Box0860_15)))

private def supportIndex_relativeHlawka330Band1Box0860 {n : ℕ} (start : ℕ) (h : start+n≤112)
    (j : Fin n) : Fin 112 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0860_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0860.support (supportIndex_relativeHlawka330Band1Box0860 0 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0860_through112 : ∀ j : Fin 48, ((model_relativeHlawka330Band1Box0860.support (supportIndex_relativeHlawka330Band1Box0860 64 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0860 : ∀ j, ((model_relativeHlawka330Band1Box0860.support j).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0860 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0860_through64 a
    rwa [hEq] at hValid
  by_cases ht112 : j.val<112
  · let a : Fin 48 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0860 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0860_through112 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0860_0_valid : leaf_relativeHlawka330Band1Box0860_0.Valid model_relativeHlawka330Band1Box0860 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0860) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0860_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0860_1_valid : leaf_relativeHlawka330Band1Box0860_1.Valid model_relativeHlawka330Band1Box0860 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0860) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0860_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0860_2_valid : leaf_relativeHlawka330Band1Box0860_2.Valid model_relativeHlawka330Band1Box0860 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0860) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0860_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0860_3_valid : leaf_relativeHlawka330Band1Box0860_3.Valid model_relativeHlawka330Band1Box0860 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0860) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0860_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0860_4_valid : leaf_relativeHlawka330Band1Box0860_4.Valid model_relativeHlawka330Band1Box0860 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0860) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0860_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0860_5_valid : leaf_relativeHlawka330Band1Box0860_5.Valid model_relativeHlawka330Band1Box0860 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0860) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0860_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0860_6_valid : leaf_relativeHlawka330Band1Box0860_6.Valid model_relativeHlawka330Band1Box0860 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0860) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0860_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0860_7_valid : leaf_relativeHlawka330Band1Box0860_7.Valid model_relativeHlawka330Band1Box0860 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0860) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0860_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0860_8_valid : leaf_relativeHlawka330Band1Box0860_8.Valid model_relativeHlawka330Band1Box0860 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0860) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0860_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0860_9_valid : leaf_relativeHlawka330Band1Box0860_9.Valid model_relativeHlawka330Band1Box0860 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0860) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0860_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0860_10_valid : leaf_relativeHlawka330Band1Box0860_10.Valid model_relativeHlawka330Band1Box0860 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0860) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0860_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0860_11_valid : leaf_relativeHlawka330Band1Box0860_11.Valid model_relativeHlawka330Band1Box0860 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0860) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0860_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0860_12_valid : leaf_relativeHlawka330Band1Box0860_12.Valid model_relativeHlawka330Band1Box0860 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0860) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0860_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0860_13_valid : leaf_relativeHlawka330Band1Box0860_13.Valid model_relativeHlawka330Band1Box0860 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0860) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band1Box0860_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0860_14_valid : leaf_relativeHlawka330Band1Box0860_14.Valid model_relativeHlawka330Band1Box0860 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0860) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0860_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0860_15_valid : leaf_relativeHlawka330Band1Box0860_15.Valid model_relativeHlawka330Band1Box0860 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0860) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0860_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0860 : tree_relativeHlawka330Band1Box0860.Valid model_relativeHlawka330Band1Box0860 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0860_0_valid,leaf_relativeHlawka330Band1Box0860_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0860_2_valid,leaf_relativeHlawka330Band1Box0860_3_valid⟩⟩,leaf_relativeHlawka330Band1Box0860_4_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0860_5_valid,leaf_relativeHlawka330Band1Box0860_6_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0860_7_valid,leaf_relativeHlawka330Band1Box0860_8_valid⟩,⟨leaf_relativeHlawka330Band1Box0860_9_valid,leaf_relativeHlawka330Band1Box0860_10_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0860_11_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0860_12_valid,⟨⟨leaf_relativeHlawka330Band1Box0860_13_valid,leaf_relativeHlawka330Band1Box0860_14_valid⟩,leaf_relativeHlawka330Band1Box0860_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0860 (p : ℝ) (hpa : (543/160 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (280323029/227381250 : ℝ) (3269356671/1515875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0860.orders model_relativeHlawka330Band1Box0860.signs := by
    simpa only [model_relativeHlawka330Band1Box0860,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0860.orders model_relativeHlawka330Band1Box0860.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0860.orders model_relativeHlawka330Band1Box0860.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0860.caps j).Valid (543/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0860_0_valid
    · exact cap_relativeHlawka330Band1Box0860_1_valid
    · exact cap_relativeHlawka330Band1Box0860_2_valid
    · exact cap_relativeHlawka330Band1Box0860_3_valid
    · exact cap_relativeHlawka330Band1Box0860_4_valid
    · exact cap_relativeHlawka330Band1Box0860_5_valid
    · exact cap_relativeHlawka330Band1Box0860_6_valid
    · exact cap_relativeHlawka330Band1Box0860_7_valid
    · exact cap_relativeHlawka330Band1Box0860_8_valid
  have hExtra : model_relativeHlawka330Band1Box0860.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0860.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0860,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0860.signs i (model_relativeHlawka330Band1Box0860.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0860 p (543/160 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridRelative17d5n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative17d5n128,support_relativeHlawka330Band1Box0860,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0860 valid_relativeHlawka330Band1Box0860
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (543/160 : ℝ)≤p) (hb : p≤(17/5 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (280323029/227381250 : ℝ) (3269356671/1515875000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0860 p ha hb X h he ht

#print axioms solution
