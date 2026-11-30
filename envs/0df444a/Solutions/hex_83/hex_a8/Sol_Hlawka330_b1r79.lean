-- Prove2me | solution 1 for Hlawka330.b1r79
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:37:36.360381+00:00
-- url     : https://prove2.me/submissions/0db0df5f-35d6-4796-b006-626b779a6d31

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (271/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1135287911039/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1560233783101/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6135287911039/5000000000000 : ℝ) ^ (271/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6135287911039/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(271/80:ℚ)) ⟨6135287911039, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13830809605179/10000000000000 : ℝ) ^ (271/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13830809605179/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(271/80:ℚ)) ⟨13830809605179, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (271/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(139656613/113481250:ℚ),(4904442861/2269625000:ℚ),(720403/1000000:ℚ),(1135287911039/5000000000000:ℚ),(1560233783101/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0790_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(205997/100000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0790_0_valid : cap_relativeHlawka330Band1Box0790_0.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0790_0) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0790_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(20587/10000000:ℚ),(485879/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0790_1_valid : cap_relativeHlawka330Band1Box0790_1.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0790_1) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0790_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(485879/25000000:ℚ),(20587/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0790_2_valid : cap_relativeHlawka330Band1Box0790_2.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0790_2) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0790_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(205997/100000000:ℚ),(268689/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0790_3_valid : cap_relativeHlawka330Band1Box0790_3.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0790_3) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0790_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(268689/25000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0790_4_valid : cap_relativeHlawka330Band1Box0790_4.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0790_4) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0790_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(485879/25000000:ℚ),(1074099/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0790_5_valid : cap_relativeHlawka330Band1Box0790_5.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0790_5) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0790_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(311143441597/312500000000:ℚ),(242791/12500000:ℚ),(242791/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0790_6_valid : cap_relativeHlawka330Band1Box0790_6.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0790_6) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0790_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(268689/25000000:ℚ),(268689/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0790_7_valid : cap_relativeHlawka330Band1Box0790_7.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0790_7) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0790_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(1074099/100000000:ℚ),(485879/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0790_8_valid : cap_relativeHlawka330Band1Box0790_8.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0790_8) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0790 : ChartReplay 128 113 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative17d5n128 (by decide) (17/12:ℚ) 1470786816226078912620542346971864493845048464964633094484164498002125102379222186036246176280704435583060866724308886885375076971500363839879271426861860593132587246543698170446438479601199076718365323033136359156181441578651938705794278730922908666034357025037614425583837588969591495395272336154771634015959215901373539387016957564832519470836916418156551926086986454379896759965342248654421108852813553682336417808932731847034527197510461380344776237988058650274190902024778700200239627811901110570026750029321993790709160034763548543200544070839967822540710947294552840381184900987316368889905436922674101788387712531911366218328770020758656521330866763411876362683626176380165973849002713835081698797220050592544294012351104748988155891534234780025652806997294310162696292790154080725387412807598878602440112894247793334480674392491755929305778693747180111392232185612349702096650349205293164840284813432607105452255058847955497270838666279776327681826027554532214182780566463870814880480344066700402650546977877283768903143311296676517849483171936579568808214415407449286323942553884820451461038627485777990347444989954318040564126907465566153145308624644553783679222114357496903741442609388039315353892846334120461749500084981017178420760981221055777907081666784232782277265250485435228025812643119346834903872397633922675008585727510532447433205507789287083358965616251117344081614946487998767016922568537702774435046840402686128780459990250461103504033515434537587918439213169219074689085078250499964696338977209096366664299905900218063842776410066352819355483029953216993077480363693524003352971771287533204434465655550871792564220070637922098486338921533010944041611373461036182074100693588308482634316732902779806333168794988727092858259354886914835753223750614018347494085154827304321672867773148220337379029591331582606351158809372368605542175548295024600261464404886828471095025699003122412692689048764208758554272354175759428467602874456832048201898083677076428333950521358558783097284930032299949922270689495361511075287452673102748103696255484733388637573779328191502565630197121277216835183492513744737883045827308763128578853501953920645376859532960155866843596440140736220657715906512308616025909439830069019107998401509132995843245773436566175367716848793072128628689140992376972797813135283489810000938395892588394622406696758787635087982949248126310878926768211925431190683315061903339828713860314867982817925185262330208116309317040168124809658137313007759744998911583353807273331662521497150920559241098821705514633840422294529945096917726774136285991278938956043152297536596076659667958842629495928962512388454006529513355501811015352161594497291856807396306634304836005003951637971407153305244703706170332528233393553731545391609269168697053792358747430628859031048430773942804141145588243478257318328179831965468146068432063975993565802118885000864039852377473105907643988771787180297614578891388 j.val
  caps := ![cap_relativeHlawka330Band1Box0790_0,cap_relativeHlawka330Band1Box0790_1,cap_relativeHlawka330Band1Box0790_2,cap_relativeHlawka330Band1Box0790_3,cap_relativeHlawka330Band1Box0790_4,cap_relativeHlawka330Band1Box0790_5,cap_relativeHlawka330Band1Box0790_6,cap_relativeHlawka330Band1Box0790_7,cap_relativeHlawka330Band1Box0790_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0790_0 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3804752756787713798051498332460442238871419737426783361512040604807307582126994992134253783461584912250222298659138335324066749382092430565480666466026844080209109143021283232679190979610804617696240047572450886271651921934800305676246792106381443 (-9945926632269930447447579/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_1 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3804752444224537253033120143665960145286216921382258962847598655191317054032885875394681474956255568900028814711683221430823091778294779267663728683720133155828881759852757702724123891299826063046354740805749016647852089897788848301713302119858305 (-1243240720639144770801009/283703125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_2 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3804572564116437239162146267583486679807736736851470195321050754661505866937581550183457795437892618121860324093991374922493686215822507975213369830826378445624100535130575258553196799435959335502946428042634572851881616846066770387574155364135043 (-39781822068724635747/9078500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_3 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3804572303647123434009148563325715364363988767272130531610901129349612871814263344444195013443283622114227750637062785951114149276511185549365858360429862431281862202408190993927522373776092948651838445233910304796427992208778254338973414627258497 (-4972727401150289991860493/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_4 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3806242484980971788448503407535047430538738282240704698294163878737173161188088298029934430076946437562228500017998267979502124443320159273317467411965385706634858710309383749261188223564734765691274084352362867301469613901971762380501911981457537 (-9949820996584276490862933/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_5 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3804463974459520776102820741145559578675441795773537679546740836642459757882307446293732643869095106781162635086520404128009465388509444711608440254638828253526671341706816224579918882176329994533948124039663000919334496946463082848923542081663107 (-9945171578659979725085493/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_6 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3804463740037138251409619355091892320293001789479152815378299141966077239328442348307707197039638233052048872812543182902047012095375290375058412484529355131050170598725906530040521806308031897077527213431370430075744193947196014124389016913678465 (-1989034261308526141603713/453925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_7 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3806219667869084119302127877036383704239003400052754950739081411564300342682574051781553306418060187383566379265131081685837429846927825559527301634060488383155583803836116068647400934453316218402200898964032831557811704727915749893961277886750849 (-9949761309652054576550433/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_8 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3804788935975397946795145356760534037250905560751798696029680071829243301408059901998720600320271013191667035956718990784438551532241150786352187971866610238499085739677526835277650841981981512406740640127225869476035155258306751895163724832358531 (-4973010635107286312793957/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_9 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3804770025903217834288652696488555861609472378636141189390555934779806686500517664285591541136489045372603256789783830417710764010984168741581721309991532069551921472413162580328580653099804823949888292948300957042946234155804759130424393421033603 (-4972985879075418078504243/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_10 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3804557613177826167758279997853299669675780952612708646769708056884000334132410643359930201314510769879109646335773080102738445215781852637999462642167579265892936704912075147350764498486955152298112540787856524970853246207072469423774203597709443 (-4972708199556204006305463/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_11 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3805220325252887710397808854408273459850491078053968076091219186328520815861152235630316487022429276546697979496674670272400115312445811702148228770718184368770942345608015927141350195114170585611080852610898082859746434848464576677734458087751942 (-4973574398569851248847579/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_12 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3805215949368416684235859337574935401748376734756140251389925624650569518850925162994805952517009781720069120219163273822592630700927632628670109119610307573879557974132663220306027583713514677180987280300215799195814096168004027781464407863509254 (-2486784346043014470429447/567406250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_13 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3805602485830072252388366038132513344898080900816531796724074509947685299587398377142703152085698792509490611750744714214894643442372431984564138072571867031927108530765561753531946473957196468285920765775400668504241892992165081868487838366744838 (-9948147943593124695125433/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_14 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3806278403699342747972660291149675348130914493248845238324146746888272223582649030828821824455590993889268122070033408884376009901123592917663013856883399046742530832564374496664183812956405499207094024107491849531167321103482167514713469982040195 (-497495730206184919234497/113481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_15 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3805611940866162757950056233499916974072163836183690208380794038553672632515228460410179558971739481972977532868819656365137628510663531624361510127515008255533921043470441328771789163211695317196521121691585424632858539763163281151357671398228230 (-1243521565140220648888509/283703125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_16 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3805679741028541125004554589295022998431984565877676746538360220626611875019364303183252518627494492417102125678267495052651049917040900070839503678859489963926432700033716208446091042763114377410008848628879806532457794878802383623091111296024838 (-2487087458846614287046179/567406250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0790_17 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3802430985418502213416138839010758677372448441709042370544626216546022615363016785053915883044640504203938219032841000265426967916795913202232296995489240613485502075905477802090150208270778877799416160789316563534802177963991493049648008012808455 (-9939857201612051952162933/2269625000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0790 : ChartTree 113 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band1Box0790_0)
              (.leaf leaf_relativeHlawka330Band1Box0790_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band1Box0790_2)
              (.leaf leaf_relativeHlawka330Band1Box0790_3)))
          (.leaf leaf_relativeHlawka330Band1Box0790_4))
        (.split 2 false
          (.split 0 true
            (.leaf leaf_relativeHlawka330Band1Box0790_5)
            (.leaf leaf_relativeHlawka330Band1Box0790_6))
          (.leaf leaf_relativeHlawka330Band1Box0790_7)))
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0790_8)
              (.leaf leaf_relativeHlawka330Band1Box0790_9))
            (.leaf leaf_relativeHlawka330Band1Box0790_10))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0790_11)
              (.leaf leaf_relativeHlawka330Band1Box0790_12))
            (.leaf leaf_relativeHlawka330Band1Box0790_13)))
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0790_14)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0790_15)
            (.leaf leaf_relativeHlawka330Band1Box0790_16)))))
    (.leaf leaf_relativeHlawka330Band1Box0790_17)

private def supportIndex_relativeHlawka330Band1Box0790 {n : ℕ} (start : ℕ) (h : start+n≤113)
    (j : Fin n) : Fin 113 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0790_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0790.support (supportIndex_relativeHlawka330Band1Box0790 0 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0790_through113 : ∀ j : Fin 49, ((model_relativeHlawka330Band1Box0790.support (supportIndex_relativeHlawka330Band1Box0790 64 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0790 : ∀ j, ((model_relativeHlawka330Band1Box0790.support j).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0790 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0790_through64 a
    rwa [hEq] at hValid
  by_cases ht113 : j.val<113
  · let a : Fin 49 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0790 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0790_through113 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0790_0_valid : leaf_relativeHlawka330Band1Box0790_0.Valid model_relativeHlawka330Band1Box0790 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0790_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_1_valid : leaf_relativeHlawka330Band1Box0790_1.Valid model_relativeHlawka330Band1Box0790 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0790_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_2_valid : leaf_relativeHlawka330Band1Box0790_2.Valid model_relativeHlawka330Band1Box0790 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0790_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_3_valid : leaf_relativeHlawka330Band1Box0790_3.Valid model_relativeHlawka330Band1Box0790 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0790_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_4_valid : leaf_relativeHlawka330Band1Box0790_4.Valid model_relativeHlawka330Band1Box0790 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0790_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_5_valid : leaf_relativeHlawka330Band1Box0790_5.Valid model_relativeHlawka330Band1Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0790_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_6_valid : leaf_relativeHlawka330Band1Box0790_6.Valid model_relativeHlawka330Band1Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0790_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_7_valid : leaf_relativeHlawka330Band1Box0790_7.Valid model_relativeHlawka330Band1Box0790 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0790_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_8_valid : leaf_relativeHlawka330Band1Box0790_8.Valid model_relativeHlawka330Band1Box0790 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band1Box0790_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_9_valid : leaf_relativeHlawka330Band1Box0790_9.Valid model_relativeHlawka330Band1Box0790 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0790_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_10_valid : leaf_relativeHlawka330Band1Box0790_10.Valid model_relativeHlawka330Band1Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0790_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_11_valid : leaf_relativeHlawka330Band1Box0790_11.Valid model_relativeHlawka330Band1Box0790 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band1Box0790_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_12_valid : leaf_relativeHlawka330Band1Box0790_12.Valid model_relativeHlawka330Band1Box0790 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0790_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_13_valid : leaf_relativeHlawka330Band1Box0790_13.Valid model_relativeHlawka330Band1Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka330Band1Box0790_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_14_valid : leaf_relativeHlawka330Band1Box0790_14.Valid model_relativeHlawka330Band1Box0790 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0790_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_15_valid : leaf_relativeHlawka330Band1Box0790_15.Valid model_relativeHlawka330Band1Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0790_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_16_valid : leaf_relativeHlawka330Band1Box0790_16.Valid model_relativeHlawka330Band1Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0790_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0790_17_valid : leaf_relativeHlawka330Band1Box0790_17.Valid model_relativeHlawka330Band1Box0790 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0790) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band1Box0790_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0790 : tree_relativeHlawka330Band1Box0790.Valid model_relativeHlawka330Band1Box0790 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0790_0_valid,leaf_relativeHlawka330Band1Box0790_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0790_2_valid,leaf_relativeHlawka330Band1Box0790_3_valid⟩⟩,leaf_relativeHlawka330Band1Box0790_4_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0790_5_valid,leaf_relativeHlawka330Band1Box0790_6_valid⟩,leaf_relativeHlawka330Band1Box0790_7_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0790_8_valid,leaf_relativeHlawka330Band1Box0790_9_valid⟩,leaf_relativeHlawka330Band1Box0790_10_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0790_11_valid,leaf_relativeHlawka330Band1Box0790_12_valid⟩,leaf_relativeHlawka330Band1Box0790_13_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0790_14_valid,⟨leaf_relativeHlawka330Band1Box0790_15_valid,leaf_relativeHlawka330Band1Box0790_16_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0790_17_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0790 (p : ℝ) (hpa : (271/80 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0790.orders model_relativeHlawka330Band1Box0790.signs := by
    simpa only [model_relativeHlawka330Band1Box0790,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0790.orders model_relativeHlawka330Band1Box0790.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0790.orders model_relativeHlawka330Band1Box0790.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0790.caps j).Valid (271/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0790_0_valid
    · exact cap_relativeHlawka330Band1Box0790_1_valid
    · exact cap_relativeHlawka330Band1Box0790_2_valid
    · exact cap_relativeHlawka330Band1Box0790_3_valid
    · exact cap_relativeHlawka330Band1Box0790_4_valid
    · exact cap_relativeHlawka330Band1Box0790_5_valid
    · exact cap_relativeHlawka330Band1Box0790_6_valid
    · exact cap_relativeHlawka330Band1Box0790_7_valid
    · exact cap_relativeHlawka330Band1Box0790_8_valid
  have hExtra : model_relativeHlawka330Band1Box0790.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0790.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0790,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0790.signs i (model_relativeHlawka330Band1Box0790.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0790 p (271/80 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridRelative17d5n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative17d5n128,support_relativeHlawka330Band1Box0790,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0790 valid_relativeHlawka330Band1Box0790
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (271/80 : ℝ)≤p) (hb : p≤(17/5 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0790 p ha hb X h he ht

#print axioms solution
