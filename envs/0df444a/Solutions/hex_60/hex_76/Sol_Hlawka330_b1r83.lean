-- Prove2me | solution 1 for Hlawka330.b1r83
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:39:30.912891+00:00
-- url     : https://prove2.me/submissions/dcf80ec8-aa8f-4d7d-adea-76caf59598e4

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
private def cap_relativeHlawka330Band1Box0830_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4829/12500000:ℚ),(202963/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0830_0_valid : cap_relativeHlawka330Band1Box0830_0.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0830_0) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(32777649/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32777649/400000000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0830_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(202963/100000000:ℚ),(202963/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0830_1_valid : cap_relativeHlawka330Band1Box0830_1.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0830_1) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0830_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997945863497/10000000000000:ℚ),(183647/50000000:ℚ),(202951/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0830_2_valid : cap_relativeHlawka330Band1Box0830_2.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0830_2) (p:=(543/160:ℚ)) (caps:=![⟨(32777649/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32777649/400000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0830_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9997945861501/10000000000000:ℚ),(183647/50000000:ℚ),(3863/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0830_3_valid : cap_relativeHlawka330Band1Box0830_3.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0830_3) (p:=(543/160:ℚ)) (caps:=![⟨(32777649/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32777649/400000000000:ℚ),(32777649/400000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(32777649/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0830_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2498972992887/2500000000000:ℚ),(367273/100000000:ℚ),(367273/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0830_4_valid : cap_relativeHlawka330Band1Box0830_4.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0830_4) (p:=(543/160:ℚ)) (caps:=![⟨(32777649/400000000000:ℚ),(32777649/400000000000:ℚ)⟩,⟨(32777649/400000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(32777649/400000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0830_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978485348561/10000000000000:ℚ),(5071/2500000:ℚ),(384827/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0830_5_valid : cap_relativeHlawka330Band1Box0830_5.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0830_5) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0830_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(202963/100000000:ℚ),(1063549/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0830_6_valid : cap_relativeHlawka330Band1Box0830_6.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0830_6) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0830_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1995697070697/2000000000000:ℚ),(384827/20000000:ℚ),(531453/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0830_7_valid : cap_relativeHlawka330Band1Box0830_7.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0830_7) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0830_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1063549/100000000:ℚ),(1063549/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0830_8_valid : cap_relativeHlawka330Band1Box0830_8.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0830_8) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0830 : ChartReplay 128 80 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative17d5n128 (by decide) (17/12:ℚ) 6915377062326694268497599146397176371533496675849137103940659689416024694147850878259758055808871194700151193861101980520620366577965271900992946913713670291565918519214534872805253549771324110107748521015975783783439663572025910796984348008051721009016118100914873455971214787302920873685250275535561047302500488032469963074470716478153967039411881687363469069007580753439093365697379902070010885575626740535626168816619296485791577891224931282832904919562716686063667616967805069885805464042337068775033822549429850849696492461955328632110103634201216340403817480730293262042239562650113329614484555103523786584373518827940789712710528702309599491907155567636387672259936307167935163859882038771702097452010055558759023039051349572166252048169226294186698814676425628205411326424428455381312427012553265058814481380075068031721652281760996998278350676010257114927677061838861378305971315109947932234527681849544560139273018247730461412464786417043083053045443805813832566815245944361942345234582355335000788158403053730873478621245697575259878398718303535262256549147367217664391116126835203802403605715542247918069475901111506579665595937944373653546699482279939485240785211490198359499593686494607037501658471192472626452153614489201398831808585453262368862150736085720535587525688662823389526134600438510900818216040136539304779748632438517901013766944500760398605160592779867648830683187261072550982913926432616589376783326281205244543563698205586987174855238877042696966143283964720896765463123482149402295553086831479352958172014168473635318909945218999499109856299023829339171539712062962526169724459502387206476224049898940778699404623332477468301402539526431126784709446539963480912336716367116859289176057346859558763497867831013079195894830195806549924915126498592467084030971291682501134265901980957453402924920377699104599895315622237149358172582441218217468121055660051231271424618685775788152910539776317172020684050311428161797648600282488906569984114825602462623336549330736848767686014414827955005646649208906447947796824950447840806226285270768746940 j.val
  caps := ![cap_relativeHlawka330Band1Box0830_0,cap_relativeHlawka330Band1Box0830_1,cap_relativeHlawka330Band1Box0830_2,cap_relativeHlawka330Band1Box0830_3,cap_relativeHlawka330Band1Box0830_4,cap_relativeHlawka330Band1Box0830_5,cap_relativeHlawka330Band1Box0830_6,cap_relativeHlawka330Band1Box0830_7,cap_relativeHlawka330Band1Box0830_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0830_0 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3817080040095049665407291369570051381481882437403222359397286837811814755989034174426287072379300489028746221898892728057945476746100360355493147912347506924926682941256039563277590313235428950032467843552653431211830158501187697811518245517824129 (-133287477077273240667/30317500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0830_1 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3817070767387478546926868685059007102474146661908174997688071398190973155277012750435318022048100087532137119605622955819381934117027815584428654909891807209787659561678252772513618179179063464647829822074200252748620925307969509144636308168380674 (-2665743113018670899319957/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0830_2 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3817493274661368571251548792723885458963676630482870551429606806003115429975237811940012142111699991638625664229791303038239016732008807095518605055218782081538436942249405661622252683804606522587348327752233887458190014094446066404327968948359426 (-666509540453861063615541/151587500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0830_3 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3817536955365289667279097806970670137766933593579851972028196187540959192395090050181731350834032294532412471726712185755821603983681433016942087630126724672137433847948781738026352951604283249027341315293251328928241013238524763373605479536398594 (-16662929109624092397/3789687500000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0830_4 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3817238535672486787203397208692405194620661704681996676813891857896082200985961082357880891177433215085509478318082191913954431838220391021020302381618878007514241357542674095639221135305163085988766506069488056040167504348757054455356358702661763 (-5331720646978767725452293/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0830_5 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3817261925816864698860449561525769846103341754570955443321022774356969138913087362479046659227990511701617143787242502523143962141054880701612047488780253733236631525960443458066203589770148669978922440226126569800398294244583864025408696860545284 (-533175315625886687679/121270000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0830_6 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3817521483488050856721372739457224072911281799050927417614767387193217858083014806035475552992734986585591977477196616894925202346091875325745623158054842056340262691714212566118508299817365299647808075226592097864815614880934346581222992605614340 (-533211570305599429491/121270000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0830_7 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3813171411525469368891298144315846481454986737220506247351222028138656948022562981123436199035619027154576221707653896533832758976775533892214245621818527994304832906738107237032685137336729840300065662754722637483623398042430379038240687839777025 (-532603978661980938747/121270000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0830_8 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3813163857915369456437399719064384574909783638166233997286242215512120117661582792653393057314784702978109831184452590152700009835535194208436394252733018429400708940704544772648586852871915163995950085493155073357562184017227189144413764081422593 (-266301458022970864653/60635000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0830_9 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3816804020763231557020362092736892359538246982330577390325580354604258330201022692162867256568136471229317520082717778902819046396022927496980323989010453705569341462854321905512852688791621855388033543256889799777290950617789512490383272144789634 (-33319460244922448954637/7579375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0830_10 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3816598145817616479479148477716493400812914897870309767629383502351249657381078475560675757281973449078340792403380509471449624803107284943250875175851373254651006716837649025189483264622669807315988420022167018552800226052178641787110451854971142 (-1066165212300247401896721/242540000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0830_11 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3817350745852865254091061353069612068097953144043146321806013264639081887054946262854141618310192262702024507216540091531108396928483468689513902154779632722124394051352505116597551780587318428606067456627976771181581610074735308272717913780392198 (-533187718653792003387/121270000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0830_12 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3817367832639849291794234957528124150308624951337887416454922202983259426892877349070035468378424973520515685941989707273655258736466143748658864077805844686869937801803307228176635837298071076461725286046375282683221041028211107361846054366982272 (-266595058364750574153/60635000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0830_13 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3810786762863911034725837548414019999499637127662976033809147273368672073890721806008294813643353084599336994129965236812833159434028706759524671202453974204412470110524703146178207671350088069691442161216070280013065017468563166723547290687279232 (-2661354569856253108351833/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0830_14 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3813721548763113361829375829211130753897648218395606281508855642833358712639449279445626704361306267388254466600685190700811661662531866015530000179764571876075494495497533035310833322431567874240390211533484235599532038864439096416374494629814400 (-5326808165537146969769127/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0830_15 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3813254110532595865854990721671867760797716166434301206054968408901413478890401718548574360507352003351780736793498182797819515025846337720475754878915486072581729319847610953072940677760186499813659007484482997588242990379794518651404280146763904 (-1331538812224602548020203/303175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0830_16 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3816180769789208569331635323657119799209469083233351107281557266592592574030553928918113955684460407803518506185626994013465394534642847021501093973712407310085358000992800015041623807329468967048954170072813005094435646004989035897905273195016320 (-2665121521523354992613199/606350000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0830 : ChartTree 80 9 :=
  .split 0 false
    (.split 2 false
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.split 2 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band1Box0830_0)
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band1Box0830_1)
                    (.leaf leaf_relativeHlawka330Band1Box0830_2))
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band1Box0830_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band1Box0830_4)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka330Band1Box0830_5)
                        (.leaf leaf_relativeHlawka330Band1Box0830_6))))))
              (.leaf leaf_relativeHlawka330Band1Box0830_7))
            (.leaf leaf_relativeHlawka330Band1Box0830_8))
          (.leaf leaf_relativeHlawka330Band1Box0830_9))
        (.leaf leaf_relativeHlawka330Band1Box0830_10))
      (.leaf leaf_relativeHlawka330Band1Box0830_11))
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0830_12)
            (.leaf leaf_relativeHlawka330Band1Box0830_13))
          (.leaf leaf_relativeHlawka330Band1Box0830_14))
        (.leaf leaf_relativeHlawka330Band1Box0830_15))
      (.leaf leaf_relativeHlawka330Band1Box0830_16))

private def supportIndex_relativeHlawka330Band1Box0830 {n : ℕ} (start : ℕ) (h : start+n≤80)
    (j : Fin n) : Fin 80 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0830_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0830.support (supportIndex_relativeHlawka330Band1Box0830 0 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0830_through80 : ∀ j : Fin 16, ((model_relativeHlawka330Band1Box0830.support (supportIndex_relativeHlawka330Band1Box0830 64 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0830 : ∀ j, ((model_relativeHlawka330Band1Box0830.support j).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0830 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0830_through64 a
    rwa [hEq] at hValid
  by_cases ht80 : j.val<80
  · let a : Fin 16 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0830 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0830_through80 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0830_0_valid : leaf_relativeHlawka330Band1Box0830_0.Valid model_relativeHlawka330Band1Box0830 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0830_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0830_1_valid : leaf_relativeHlawka330Band1Box0830_1.Valid model_relativeHlawka330Band1Box0830 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0830_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0830_2_valid : leaf_relativeHlawka330Band1Box0830_2.Valid model_relativeHlawka330Band1Box0830 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0830_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0830_3_valid : leaf_relativeHlawka330Band1Box0830_3.Valid model_relativeHlawka330Band1Box0830 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0830_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0830_4_valid : leaf_relativeHlawka330Band1Box0830_4.Valid model_relativeHlawka330Band1Box0830 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0830_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0830_5_valid : leaf_relativeHlawka330Band1Box0830_5.Valid model_relativeHlawka330Band1Box0830 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka330Band1Box0830_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0830_6_valid : leaf_relativeHlawka330Band1Box0830_6.Valid model_relativeHlawka330Band1Box0830 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0830_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0830_7_valid : leaf_relativeHlawka330Band1Box0830_7.Valid model_relativeHlawka330Band1Box0830 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0830_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0830_8_valid : leaf_relativeHlawka330Band1Box0830_8.Valid model_relativeHlawka330Band1Box0830 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0830_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0830_9_valid : leaf_relativeHlawka330Band1Box0830_9.Valid model_relativeHlawka330Band1Box0830 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0830_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0830_10_valid : leaf_relativeHlawka330Band1Box0830_10.Valid model_relativeHlawka330Band1Box0830 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0830_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0830_11_valid : leaf_relativeHlawka330Band1Box0830_11.Valid model_relativeHlawka330Band1Box0830 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0830_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0830_12_valid : leaf_relativeHlawka330Band1Box0830_12.Valid model_relativeHlawka330Band1Box0830 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band1Box0830_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0830_13_valid : leaf_relativeHlawka330Band1Box0830_13.Valid model_relativeHlawka330Band1Box0830 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0830_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0830_14_valid : leaf_relativeHlawka330Band1Box0830_14.Valid model_relativeHlawka330Band1Box0830 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0830_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0830_15_valid : leaf_relativeHlawka330Band1Box0830_15.Valid model_relativeHlawka330Band1Box0830 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0830_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0830_16_valid : leaf_relativeHlawka330Band1Box0830_16.Valid model_relativeHlawka330Band1Box0830 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0830) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0830_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0830 : tree_relativeHlawka330Band1Box0830.Valid model_relativeHlawka330Band1Box0830 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0830_0_valid,⟨⟨leaf_relativeHlawka330Band1Box0830_1_valid,leaf_relativeHlawka330Band1Box0830_2_valid⟩,⟨leaf_relativeHlawka330Band1Box0830_3_valid,⟨leaf_relativeHlawka330Band1Box0830_4_valid,⟨leaf_relativeHlawka330Band1Box0830_5_valid,leaf_relativeHlawka330Band1Box0830_6_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0830_7_valid⟩,leaf_relativeHlawka330Band1Box0830_8_valid⟩,leaf_relativeHlawka330Band1Box0830_9_valid⟩,leaf_relativeHlawka330Band1Box0830_10_valid⟩,leaf_relativeHlawka330Band1Box0830_11_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0830_12_valid,leaf_relativeHlawka330Band1Box0830_13_valid⟩,leaf_relativeHlawka330Band1Box0830_14_valid⟩,leaf_relativeHlawka330Band1Box0830_15_valid⟩,leaf_relativeHlawka330Band1Box0830_16_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0830 (p : ℝ) (hpa : (543/160 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (280323029/227381250 : ℝ) (3269356671/1515875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0830.orders model_relativeHlawka330Band1Box0830.signs := by
    simpa only [model_relativeHlawka330Band1Box0830,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0830.orders model_relativeHlawka330Band1Box0830.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0830.orders model_relativeHlawka330Band1Box0830.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0830.caps j).Valid (543/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0830_0_valid
    · exact cap_relativeHlawka330Band1Box0830_1_valid
    · exact cap_relativeHlawka330Band1Box0830_2_valid
    · exact cap_relativeHlawka330Band1Box0830_3_valid
    · exact cap_relativeHlawka330Band1Box0830_4_valid
    · exact cap_relativeHlawka330Band1Box0830_5_valid
    · exact cap_relativeHlawka330Band1Box0830_6_valid
    · exact cap_relativeHlawka330Band1Box0830_7_valid
    · exact cap_relativeHlawka330Band1Box0830_8_valid
  have hExtra : model_relativeHlawka330Band1Box0830.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0830.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0830,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0830.signs i (model_relativeHlawka330Band1Box0830.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0830 p (543/160 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridRelative17d5n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative17d5n128,support_relativeHlawka330Band1Box0830,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0830 valid_relativeHlawka330Band1Box0830
private def cap_relativeHlawka330Band1Box0831_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978485348561/10000000000000:ℚ),(384827/20000000:ℚ),(5071/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0831_2_valid : cap_relativeHlawka330Band1Box0831_2.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0831_2) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0831_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1063549/100000000:ℚ),(202963/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0831_3_valid : cap_relativeHlawka330Band1Box0831_3.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0831_3) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0831_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995697070697/2000000000000:ℚ),(531453/50000000:ℚ),(384827/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0831_4_valid : cap_relativeHlawka330Band1Box0831_4.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0831_4) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0831_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(622312387981/625000000000:ℚ),(1922973/100000000:ℚ),(1922973/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0831_6_valid : cap_relativeHlawka330Band1Box0831_6.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0831_6) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0831 : ChartReplay 128 138 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative17d5n128 (by decide) (17/12:ℚ) 240953986147081941859949581191060615788567189972110470945016227945803979888779461294917097877754450665809263148648630318474934972869096614608767585360975329529571083880038261067669466545338541600795211170642089468219067803161772669645135062716551632962347677914533452028195955887869029220691496723887164185379361660617029153265716615341378767204522211469402134140281848424855180434006479630817158825390496130653125775155597280550261263999682218102306227639714294513264693718181559565672423028272697038897525760904270152530540015679295837939420107076834017377624788744202894468012718623984228458735386682988430707742293788793793875727452688155215156787295040666714188769299982920040032319658165242253212709153657133213244022301501275409004136971207318575073467237647856862809536230660361361456572083731830197500177119812641089530977298049595704122114730959666487466736100084711646135470420312321563769893551597111378870494040437754286191556351191170962528353116280773127098701220836933161521139353968367373298218559865490806891534566213309543237856084955744675167095673388582987745157705524203852482795167310656769091463284417623079748613376868865068949254670522235239233122903489091129873499292327647802975235884942022611367751094483170416547605912851846284658751295344504053187784647662173975847113699170781743550933028996247493420037304962864756917296583878656340165964445629166978199318795662343381195478656579360811209394479051975329573582304322573676780707350686853430748428250017408632886964177799132606600041651354484021617823512591091621080285572779146365559627024557160404959503371646621534237129278910056347293389509569316218577338379036401127088726295297453490401502990334093048512908402294489870870962888620602842901003863724505441761894411707199316998623486694225104113090633931117477192676376125471278987820220427484916233998326778358962907350681224365304897023207167720825345225283712903013648097592716573559096970742789564080068875451678115520544655230945186127473834094648184618565364200625694233233299330761263370646458306968260281319363666871163431109776089014003300242265475174202704138988241554258769849603793298527229517358122609514971838651667301520812565355581710988046699187040535095423349493804477975766345010081839884125671722765159282460271588076102882203310499890599215143767045770701974505375012585721061650040525676474422960710638472359525038324553192700134566705541081415882776691531386343732977807903764399161870156824554050214209645123694729886568859962273945105206690633079760557991022193557319958169350237589438967335671207216593855420962460101411361057940845556444755402932062015877838027724127722072987724190639782919501729114213491165671296251078460686858095880789210164656352722502182101097949538346408644304239715802148708572285313273311580200655499875310817453331402997813550518475176207031460609219167907929878224687862567859428651351551224675509803576701388401556926168734188425960605215963307963058454890787807588135630438601522908104341087088526450068713547944073654538739525770152397130691982134946539918280334217118568363844646253029854012173582831061900066142264242757072338906366716347193244287483103904059964461744781654224371652814433128601501710795631924132464420996268715349614444216711675173567059165315123240470340709966891512014157928939702845120635456918287864980772550536754030811364626027737102632292652596261954912816272838969414110256437985176298975552788185492497424830665904183707615004189197685070304170489544022195718299357399323174667061405880354461084048338015181314464294387571104481935422741745806684756 j.val
  caps := ![cap_relativeHlawka330Band1Box0830_6,cap_relativeHlawka330Band1Box0830_1,cap_relativeHlawka330Band1Box0831_2,cap_relativeHlawka330Band1Box0831_3,cap_relativeHlawka330Band1Box0831_4,cap_relativeHlawka330Band1Box0830_8,cap_relativeHlawka330Band1Box0831_6,cap_relativeHlawka330Band1Box0830_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0831_0 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3817384815239108199930052451836635910405902137623228935795864780129140862098222723993977652961606876029384995193164198434200539908731828543162685124534197107395502028352059626198135987643165936640065993179505593833934384172581985069021766020386945 (-533192480547836131503/121270000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_1 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3817344989481030702130398081444318871993974855841696912736393978094656619498012203757082780229394714632433825957130253217403321900212655598794675732792009290160279256268144437362885262420060618303479634062442257608462124421617732211827036285010049 (-5331869287300198250813541/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_2 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3817586131971731991576818249231002465487882344347869149102287557767070315352234773419263324776140295819941190658316426617870176831279401481911538430691695673087088401117509829909870848956172889218215294204412446712140567916328667360841526361006209 (-53322059860991572227/12127000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_3 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3817548025311125261018298536782224742664208903429970967916455450530060082492181195738217465150244637934002123812222919241062793524467011455641202885332866560251988984586205508984113897091329353729616340930321712210618264731800632095939097314148481 (-5332152780360420487082793/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_4 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3806273454782380930306046658307556886656684797781415593574491293933130917562144167491773265260416187847971299996164116286118929134033579853666195719524991719166173072699438030377296076558472913515225922865413610168763300153322656393347019797307521 (-2658202496182730566973199/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_5 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3817529792459160805306106927516545221131743593552537769130145601553589594307325572878992540370338881014210952884209637198909688366333043567047409106669781036302157846455801935018064635696349140393690751711575823577791058913662886797652828278141057 (-2666063651958664220582793/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_6 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3816824806214471605370551198400936781883629952073101855233539958880298738634286027260036498523744881463807660943139695047450170545819444351427768202754171856459802679497958921391071590645367482098102814706850513614156516193213626621176580303753474 (-5331142696115071105500873/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_7 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3816459888705860031220755155407361203953214339412199527551874431525262255087927079916578263060946840220815496503793564668941474287736448011202946251733183177488003311812889136269977427235757311432958613731894695735334388155596232247856334820872450 (-5330632869795978755340873/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_8 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3817402475058582902683625290660753742157678335126978048354000155203261618939778261002161726261447639762560783496335916468349899645912220842368421905188328370018466815571869715273612950437068950580980757641307113567671571627833884562254716789330178 (-5331949462000548458940873/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_9 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3817110827567938631480997059483583152518291610069533121839270639549435133938129239434399346221923789593493222341748037131323700472537237214966899649776963836263419903961183580127776369890337289685366628189754218295532560909157679906712984915022082 (-5331542304050034235527381/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_10 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3816392531341315400233889754611880022646159068467594823345606299293621492709607901883826320473048110841259651617661111874803406560492623262887245198425192289059399235957032967868122090756115288237237141097497901635065949345405070466424625280651394 (-5330538786506528128842279/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_11 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3816359061034493705726317081133403008367829911351348377650484147636112732046238320869416844355389006659023554372564290787388488260453985854975832482091173236873944510556261993508762989658067047330671766193472292470579773196846682624338648464888070 (-2665246025982829139053167/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_12 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3816900003705361389796641403567329358641541709166214997992971846511165746441740806958379839177963936614799873544271440269306252800561791123496325823906720263487055730586690645625303933583159599539672745498500711573815117761843225089884772479594626 (-2665623860989756182969297/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_13 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3816935740095212302145886891225290386795661590872393453506579344331198271870252004327714096612588603087414428487503771349498534656159747076173090689776078403738435585723435434711867616527867337427282327828396340315528314184829813788940235227533574 (-2665648744814610312563337/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_14 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3814130589773480744287893969050444172090474793811321169291594241833380783930346861783226491128590435739810703939211613983467336776276166307685195812978983013751461744765974914914466372848586876535400461166002164747700025886901412174474459793854727 (-5327379491823730999860003/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_15 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3816869346467128979343372206140960480873803594586639806820631352600216418665426880198852742101781422894960944362184421196324067974094011164362087847307516719412774917019726619440866324648478296645967196008186869617245847150742970844755749447667970 (-5331204833178893112510873/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_16 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3816781073416687541784624238479756809511114176679893594828634554704159539095107307838967852627623488207902064446230205060991065186096714222300847388404274262611966746149590970490459470658794367093931018628171578166762798086903829264345334874902790 (-5331081498092127871648533/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0831_17 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3813693886921989431620401465033707620774103011935904693236174829291839123851720082013878348836998747969762166617134379655248087545149969348222999626250221715713427389879714316008926538933344430300218347379074873726853859415670094057656842464792839 (-1065353908719313277631279/242540000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0831 : ChartTree 138 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0831_0)
            (.leaf leaf_relativeHlawka330Band1Box0831_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0831_2)
            (.leaf leaf_relativeHlawka330Band1Box0831_3)))
        (.leaf leaf_relativeHlawka330Band1Box0831_4))
      (.leaf leaf_relativeHlawka330Band1Box0831_5))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0831_6)
              (.leaf leaf_relativeHlawka330Band1Box0831_7))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0831_8)
              (.leaf leaf_relativeHlawka330Band1Box0831_9)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0831_10)
              (.leaf leaf_relativeHlawka330Band1Box0831_11))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0831_12)
              (.leaf leaf_relativeHlawka330Band1Box0831_13))))
        (.leaf leaf_relativeHlawka330Band1Box0831_14))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0831_15)
          (.leaf leaf_relativeHlawka330Band1Box0831_16))
        (.leaf leaf_relativeHlawka330Band1Box0831_17)))

private def supportIndex_relativeHlawka330Band1Box0831 {n : ℕ} (start : ℕ) (h : start+n≤138)
    (j : Fin n) : Fin 138 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0831_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0831.support (supportIndex_relativeHlawka330Band1Box0831 0 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0831_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0831.support (supportIndex_relativeHlawka330Band1Box0831 64 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0831_through138 : ∀ j : Fin 10, ((model_relativeHlawka330Band1Box0831.support (supportIndex_relativeHlawka330Band1Box0831 128 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0831 : ∀ j, ((model_relativeHlawka330Band1Box0831.support j).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0831 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0831_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0831 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0831_through128 a
    rwa [hEq] at hValid
  by_cases ht138 : j.val<138
  · let a : Fin 10 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0831 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0831_through138 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0831_0_valid : leaf_relativeHlawka330Band1Box0831_0.Valid model_relativeHlawka330Band1Box0831 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0831_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_1_valid : leaf_relativeHlawka330Band1Box0831_1.Valid model_relativeHlawka330Band1Box0831 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0831_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_2_valid : leaf_relativeHlawka330Band1Box0831_2.Valid model_relativeHlawka330Band1Box0831 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0831_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_3_valid : leaf_relativeHlawka330Band1Box0831_3.Valid model_relativeHlawka330Band1Box0831 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0831_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_4_valid : leaf_relativeHlawka330Band1Box0831_4.Valid model_relativeHlawka330Band1Box0831 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0831_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_5_valid : leaf_relativeHlawka330Band1Box0831_5.Valid model_relativeHlawka330Band1Box0831 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0831_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_6_valid : leaf_relativeHlawka330Band1Box0831_6.Valid model_relativeHlawka330Band1Box0831 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0831_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_7_valid : leaf_relativeHlawka330Band1Box0831_7.Valid model_relativeHlawka330Band1Box0831 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0831_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_8_valid : leaf_relativeHlawka330Band1Box0831_8.Valid model_relativeHlawka330Band1Box0831 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0831_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_9_valid : leaf_relativeHlawka330Band1Box0831_9.Valid model_relativeHlawka330Band1Box0831 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0831_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_10_valid : leaf_relativeHlawka330Band1Box0831_10.Valid model_relativeHlawka330Band1Box0831 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0831_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_11_valid : leaf_relativeHlawka330Band1Box0831_11.Valid model_relativeHlawka330Band1Box0831 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0831_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_12_valid : leaf_relativeHlawka330Band1Box0831_12.Valid model_relativeHlawka330Band1Box0831 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0831_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_13_valid : leaf_relativeHlawka330Band1Box0831_13.Valid model_relativeHlawka330Band1Box0831 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0831_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_14_valid : leaf_relativeHlawka330Band1Box0831_14.Valid model_relativeHlawka330Band1Box0831 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0831_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_15_valid : leaf_relativeHlawka330Band1Box0831_15.Valid model_relativeHlawka330Band1Box0831 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0831_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_16_valid : leaf_relativeHlawka330Band1Box0831_16.Valid model_relativeHlawka330Band1Box0831 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0831_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0831_17_valid : leaf_relativeHlawka330Band1Box0831_17.Valid model_relativeHlawka330Band1Box0831 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0831) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0831_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0831 : tree_relativeHlawka330Band1Box0831.Valid model_relativeHlawka330Band1Box0831 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0831_0_valid,leaf_relativeHlawka330Band1Box0831_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0831_2_valid,leaf_relativeHlawka330Band1Box0831_3_valid⟩⟩,leaf_relativeHlawka330Band1Box0831_4_valid⟩,leaf_relativeHlawka330Band1Box0831_5_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0831_6_valid,leaf_relativeHlawka330Band1Box0831_7_valid⟩,⟨leaf_relativeHlawka330Band1Box0831_8_valid,leaf_relativeHlawka330Band1Box0831_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0831_10_valid,leaf_relativeHlawka330Band1Box0831_11_valid⟩,⟨leaf_relativeHlawka330Band1Box0831_12_valid,leaf_relativeHlawka330Band1Box0831_13_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0831_14_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0831_15_valid,leaf_relativeHlawka330Band1Box0831_16_valid⟩,leaf_relativeHlawka330Band1Box0831_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0831 (p : ℝ) (hpa : (543/160 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (280323029/227381250 : ℝ) (3269356671/1515875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0831.orders model_relativeHlawka330Band1Box0831.signs := by
    simpa only [model_relativeHlawka330Band1Box0831,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0831.orders model_relativeHlawka330Band1Box0831.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0831.orders model_relativeHlawka330Band1Box0831.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0831.caps j).Valid (543/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0830_6_valid
    · exact cap_relativeHlawka330Band1Box0830_1_valid
    · exact cap_relativeHlawka330Band1Box0831_2_valid
    · exact cap_relativeHlawka330Band1Box0831_3_valid
    · exact cap_relativeHlawka330Band1Box0831_4_valid
    · exact cap_relativeHlawka330Band1Box0830_8_valid
    · exact cap_relativeHlawka330Band1Box0831_6_valid
    · exact cap_relativeHlawka330Band1Box0830_7_valid
  have hExtra : model_relativeHlawka330Band1Box0831.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0831.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0831,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0831.signs i (model_relativeHlawka330Band1Box0831.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0831 p (543/160 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridRelative17d5n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative17d5n128,support_relativeHlawka330Band1Box0831,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0831 valid_relativeHlawka330Band1Box0831
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (543/160 : ℝ)≤p) (hb : p≤(17/5 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (280323029/227381250 : ℝ) (3269356671/1515875000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0830 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0831 p ha hb X h he ht

#print axioms solution
