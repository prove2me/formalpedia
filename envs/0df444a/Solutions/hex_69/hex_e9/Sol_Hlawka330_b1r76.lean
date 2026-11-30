-- Prove2me | solution 1 for Hlawka330.b1r76
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:36:31.626037+00:00
-- url     : https://prove2.me/submissions/55ac2843-d249-498f-a2e5-57edc22bc93f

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
private def cap_relativeHlawka330Band1Box0760_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(205997/100000000:ℚ),(268689/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0760_0_valid : cap_relativeHlawka330Band1Box0760_0.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0760_0) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0760_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(268689/25000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0760_1_valid : cap_relativeHlawka330Band1Box0760_1.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0760_1) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0760_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(268689/25000000:ℚ),(268689/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0760_2_valid : cap_relativeHlawka330Band1Box0760_2.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0760_2) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0760_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(1074099/100000000:ℚ),(485879/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0760_3_valid : cap_relativeHlawka330Band1Box0760_3.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0760_3) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0760_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(485879/25000000:ℚ),(20587/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0760_4_valid : cap_relativeHlawka330Band1Box0760_4.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0760_4) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0760_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(205997/100000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0760_5_valid : cap_relativeHlawka330Band1Box0760_5.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0760_5) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0760_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(20587/10000000:ℚ),(485879/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0760_6_valid : cap_relativeHlawka330Band1Box0760_6.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0760_6) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0760_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(498914050449/500000000000:ℚ),(485879/25000000:ℚ),(7871/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0760_7_valid : cap_relativeHlawka330Band1Box0760_7.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0760_7) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(416882403/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0760_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9987405231367/10000000000000:ℚ),(606789/50000000:ℚ),(20587/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0760_8_valid : cap_relativeHlawka330Band1Box0760_8.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0760_8) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(34458138251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34458138251/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0760_9 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(249000813909/250000000000:ℚ),(1336727/50000000:ℚ),(102749/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0760_9_valid : cap_relativeHlawka330Band1Box0760_9.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0760_9) (p:=(271/80:ℚ)) (caps:=![⟨(34458138251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34458138251/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0760_10 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4992662349563/5000000000000:ℚ),(606753/50000000:ℚ),(74477/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0760_10_valid : cap_relativeHlawka330Band1Box0760_10.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0760_10) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(34458138251/10000000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(34458138251/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0760_11 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4978978903659/5000000000000:ℚ),(1336649/50000000:ℚ),(1452/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0760_11_valid : cap_relativeHlawka330Band1Box0760_11.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0760_11) (p:=(271/80:ℚ)) (caps:=![⟨(34458138251/10000000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(34458138251/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0760_12 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2494050250267/2500000000000:ℚ),(971701/50000000:ℚ),(74477/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0760_12_valid : cap_relativeHlawka330Band1Box0760_12.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0760_12) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0760_13 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(311143441597/312500000000:ℚ),(242791/12500000:ℚ),(242791/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0760_13_valid : cap_relativeHlawka330Band1Box0760_13.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0760_13) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0760_14 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(485879/25000000:ℚ),(1074099/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0760_14_valid : cap_relativeHlawka330Band1Box0760_14.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0760_14) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0760 : ChartReplay 128 113 15 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative17d5n128 (by decide) (17/12:ℚ) 1538425756669922823889002097292980463267977035652228683738562792844715934644075682609426648669818610356391282859832560513599230722410986712472471158748309327333833768545540285155415606860047700857194855240954710409622056675214923712944640309304693982804297222203687365507324338319119271075825233695758484075895990567451409941574622005203331006398431834069308249144019760874482801587018603305681750774413275825298248255824346203711433556273175204515380100006585727556395864902194568261191760014478305819458457008004322114146383799426328139609823520825374413015581170968372805852097073004383506209046880035251482955587818954033438970699315299101338991763933183400202632109874761061823852981667240348289429331764394786574137469376361736019925847579102412108719771177388752841343799278713345834722692516135350114440666983468356979771826497097388977892790328015315517005547539670030855082095880589578362615799999158401597612641120307514294400710138096330191030399725904360624888610583023080185509138091769878628528857423279043570377945846244993785890177876118807840108323283716495809092451088928106670613553043430697506621800052804207889933445292771791565857924738014257381065822340772551006929617609441631620256564288307373038062595851183298575253675202637196132370649092129399611415013244898439488348850175689085287550787274083731877454558719608464174386038192363427527978806313258601725949001945907034356657951728696344517579834937890330898664833739257545076875899654393316183005413720336868825482222725856628605201402035190651695439259823891914035809096119942795207969642453294920725295026960256960089646105418755079802798117012209197737970687132426179366924673628195079941529479661886780225530809587834365099257615325227115711459689737032692603905017653117633465470719476648262847543081903153867191569983838810862428508024995720199739045552871742670694543423941115429024848023212685136168306019055100502905844974722480840650085930502756569075104832659347503512557479826643407444728522880671345293327381239452159725228531660417884779792963311120425300296438727351289721064811789440941342816066409602711732225275681342022203594044187917313288621143486068746341044742996686099996094793292947378604710092259337480788251943627720790249805729472964609340742004896263643944704017282293244066421325581476275717602761741923952549010364936017385154635555232193375490987897971810427174725854932246486490072305377123320840209502719235530718101591723780432195044574412936352585854803816798890789165395193596575133047271320726282268619527824334867622786744612620663415949873901834867662863450884132037091588699218427221277839381655371683377111771635441572484909376309799099982321781915227807046078809571635665088733633554091087051804265904478609452953567539129539800919191942827959519754543117503806409499139126946900838752692162986361893425495026035674308413208311008077133337206212599860869514240190327057841474818553198882398842366193488 j.val
  caps := ![cap_relativeHlawka330Band1Box0760_0,cap_relativeHlawka330Band1Box0760_1,cap_relativeHlawka330Band1Box0760_2,cap_relativeHlawka330Band1Box0760_3,cap_relativeHlawka330Band1Box0760_4,cap_relativeHlawka330Band1Box0760_5,cap_relativeHlawka330Band1Box0760_6,cap_relativeHlawka330Band1Box0760_7,cap_relativeHlawka330Band1Box0760_8,cap_relativeHlawka330Band1Box0760_9,cap_relativeHlawka330Band1Box0760_10,cap_relativeHlawka330Band1Box0760_11,cap_relativeHlawka330Band1Box0760_12,cap_relativeHlawka330Band1Box0760_13,cap_relativeHlawka330Band1Box0760_14]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0760_0 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3805677891696412605359630838719648247435740469992425418288799726672061692243453476846314446684863224798210553285218921957241379514707029368361669003369821365319595116130572340146287638971896478745601395965091152205730891245081523669758744427208833 (-497417249746983958957119/113481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0760_1 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3804784586137857862747102177292198859026847625917972903451255104154692808503559988097824730575396943499866087048663427678280460839639887270123432738484934601451589675550650144403124992772538585610913765001982832564634820131554985647894640716509313 (-497300481106175079600747/113481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0760_2 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3806024394024540364759387569898899700065867132583823832374781381491511289551723565795687245512951192718156473279411337217716932237605660038865050211332275507786310240423089594584419374175168209357929192150779110044902350340876158965468145494311172 (-4974625337510961234672579/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0760_3 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3797501812030584406804931712267997855241628877953506662317205823044923751069840774650856698801063966769070986145131140752368824789802610544210477321948669710166296912392780954234250128646514090581493558364121159791396312531431255586356467643326593 (-1985394383066858527386213/453925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0760_4 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3806063073717636960516889953249008498626052829583096066256076417304181686413021976464974318557847665728682337912958500446977315390791745855945534580977488429202082465863554372296631152654319239007694975319580998946310035348021942014433692410232963 (-9949351789157788713635493/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0760_5 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3805100248899233231131588289829714493316076545675330023143439891694824654788932749194968382073751117342396400599979618255027753387659188426394211635025691060225480268489959256050883249771060184450919990535228048709303002399092221812505020675289219 (-9946834895703277146387519/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0760_6 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3805952582634729849384537141484711588327456866508371547941943724554444573151821122971936102133787008138276530158401112409099327490179971001264916890784945704396941481428776783638551854848219680657117874438932329486397514992316550658634205487743242 (-4974531526341247134868263/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0760_7 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3805616290703702680426887362491398343861265489066314929297531526809534789193303664831955733052820816990224066884009854535392282020087864382144018302937308690883869991430512515694130782290061718528672518065318205613365239088404639836229187321593984 (-9948183998489449658493201/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0760_8 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3805420235451217397746013051415122156810083138814532211020489230014313831566427978066204170794389707824885078331455918749522631638282167070940026237602208228176518670527858529602322127612073873302724176832114500483425410561079006156134929412178188 (-9947671411833945077710647/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0760_9 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3800186703670141912218343966178655077967478588412863681847957889459848603567622329385414035207450622704306141355676903494435601266323987802790219755378072025946738754067628385739183766837288622747891665558724028920913812759380562343213117105553668 (-4966995323735597047385493/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0760_10 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3805502387472785247024358953886360164061409739013590555058093515312610358843025534386716967356068221653735887340121468550210172256966262016328587750857677693703684370012963302512519151984538475833093490852499442755588427056510987217419567559966850 (-1243485776093855162537457/283703125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0760_11 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3806088052724828963110168297710352134186418150614177786523385579741516908185730707821310944529921706778429954139589752367048817506305830923272882900679442001533846730849431968563745829578644223158156775363453087551168314094493734662901843743408258 (-9949417114688785915760493/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0760_12 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3804514844116503285705415263211620033927210373168219398337214130082892394195724616620080296191230482951794520620591184492469668640604045854405519600523422910412348661195348421084640653389072260089795531139924530702828122889244351853648857760841998 (-4972652269803653710254243/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0760_13 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3804801672924842319230832786093641142971133079525679060922845340518277792468240077685775648257139166354279271806520322308651161079425938927917156801542357886835981620749027795594445117776919540968328906679966387040954290412315047808927060983595268 (-795684365932204986777/181570000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0760_14 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3805672630216274472262962386356976593481079209246665650348311288537459201191453746470581399176912300254386351500941501570639453920818501522911984601404117219995657657613337864059428028685309259853360321442429207400844406412336895012249972187644164 (-310885348033763518639833/70925781250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0760_15 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3806125482165219672585829925942970179948503974235758071731970799065509674942180743333266808718650634502848101719264614942493082103760784405184904438112155862861965305888707106482478102838824959548001706972414519297679226403404851925957382794727554 (-9949515068901041013797649/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0760_16 : ReplayLeaf 113 15 := (decodeReplayLeaf 16 3802864718919816684736100149630827701447487101220154373462977977521187980452743002129782994766662859337718963645291880007639276168743310893801284293277425172900321778590106202867089995130747177334014682669643398899667158708300353334761980784591118 (-4970495534422312294891743/1134812500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0760 : ChartTree 113 15 :=
  .split 0 false
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band1Box0760_0)
      (.leaf leaf_relativeHlawka330Band1Box0760_1))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band1Box0760_2)
              (.leaf leaf_relativeHlawka330Band1Box0760_3))
            (.split 2 true
              (.split 0 true
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0760_4)
                  (.leaf leaf_relativeHlawka330Band1Box0760_5))
                (.split 1 false
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band1Box0760_6)
                    (.leaf leaf_relativeHlawka330Band1Box0760_7))
                  (.leaf leaf_relativeHlawka330Band1Box0760_8)))
              (.leaf leaf_relativeHlawka330Band1Box0760_9)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0760_10)
            (.leaf leaf_relativeHlawka330Band1Box0760_11)))
        (.leaf leaf_relativeHlawka330Band1Box0760_12))
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0760_13)
            (.leaf leaf_relativeHlawka330Band1Box0760_14))
          (.leaf leaf_relativeHlawka330Band1Box0760_15))
        (.leaf leaf_relativeHlawka330Band1Box0760_16)))

private def supportIndex_relativeHlawka330Band1Box0760 {n : ℕ} (start : ℕ) (h : start+n≤113)
    (j : Fin n) : Fin 113 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0760_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0760.support (supportIndex_relativeHlawka330Band1Box0760 0 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0760_through113 : ∀ j : Fin 49, ((model_relativeHlawka330Band1Box0760.support (supportIndex_relativeHlawka330Band1Box0760 64 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0760 : ∀ j, ((model_relativeHlawka330Band1Box0760.support j).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0760 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0760_through64 a
    rwa [hEq] at hValid
  by_cases ht113 : j.val<113
  · let a : Fin 49 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0760 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0760_through113 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0760_0_valid : leaf_relativeHlawka330Band1Box0760_0.Valid model_relativeHlawka330Band1Box0760 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka330Band1Box0760_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0760_1_valid : leaf_relativeHlawka330Band1Box0760_1.Valid model_relativeHlawka330Band1Box0760 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0760_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0760_2_valid : leaf_relativeHlawka330Band1Box0760_2.Valid model_relativeHlawka330Band1Box0760 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0760_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0760_3_valid : leaf_relativeHlawka330Band1Box0760_3.Valid model_relativeHlawka330Band1Box0760 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0760_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0760_4_valid : leaf_relativeHlawka330Band1Box0760_4.Valid model_relativeHlawka330Band1Box0760 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0760_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0760_5_valid : leaf_relativeHlawka330Band1Box0760_5.Valid model_relativeHlawka330Band1Box0760 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0760_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0760_6_valid : leaf_relativeHlawka330Band1Box0760_6.Valid model_relativeHlawka330Band1Box0760 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0760_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0760_7_valid : leaf_relativeHlawka330Band1Box0760_7.Valid model_relativeHlawka330Band1Box0760 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0760_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0760_8_valid : leaf_relativeHlawka330Band1Box0760_8.Valid model_relativeHlawka330Band1Box0760 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0760_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0760_9_valid : leaf_relativeHlawka330Band1Box0760_9.Valid model_relativeHlawka330Band1Box0760 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0760_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0760_10_valid : leaf_relativeHlawka330Band1Box0760_10.Valid model_relativeHlawka330Band1Box0760 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0760_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0760_11_valid : leaf_relativeHlawka330Band1Box0760_11.Valid model_relativeHlawka330Band1Box0760 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0760_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0760_12_valid : leaf_relativeHlawka330Band1Box0760_12.Valid model_relativeHlawka330Band1Box0760 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0760_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0760_13_valid : leaf_relativeHlawka330Band1Box0760_13.Valid model_relativeHlawka330Band1Box0760 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0760_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0760_14_valid : leaf_relativeHlawka330Band1Box0760_14.Valid model_relativeHlawka330Band1Box0760 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0760_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0760_15_valid : leaf_relativeHlawka330Band1Box0760_15.Valid model_relativeHlawka330Band1Box0760 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0760_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0760_16_valid : leaf_relativeHlawka330Band1Box0760_16.Valid model_relativeHlawka330Band1Box0760 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0760) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0760_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0760 : tree_relativeHlawka330Band1Box0760.Valid model_relativeHlawka330Band1Box0760 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band1Box0760_0_valid,leaf_relativeHlawka330Band1Box0760_1_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0760_2_valid,leaf_relativeHlawka330Band1Box0760_3_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0760_4_valid,leaf_relativeHlawka330Band1Box0760_5_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0760_6_valid,leaf_relativeHlawka330Band1Box0760_7_valid⟩,leaf_relativeHlawka330Band1Box0760_8_valid⟩⟩,leaf_relativeHlawka330Band1Box0760_9_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0760_10_valid,leaf_relativeHlawka330Band1Box0760_11_valid⟩⟩,leaf_relativeHlawka330Band1Box0760_12_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0760_13_valid,leaf_relativeHlawka330Band1Box0760_14_valid⟩,leaf_relativeHlawka330Band1Box0760_15_valid⟩,leaf_relativeHlawka330Band1Box0760_16_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0760 (p : ℝ) (hpa : (271/80 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0760.orders model_relativeHlawka330Band1Box0760.signs := by
    simpa only [model_relativeHlawka330Band1Box0760,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0760.orders model_relativeHlawka330Band1Box0760.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0760.orders model_relativeHlawka330Band1Box0760.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0760.caps j).Valid (271/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0760_0_valid
    · exact cap_relativeHlawka330Band1Box0760_1_valid
    · exact cap_relativeHlawka330Band1Box0760_2_valid
    · exact cap_relativeHlawka330Band1Box0760_3_valid
    · exact cap_relativeHlawka330Band1Box0760_4_valid
    · exact cap_relativeHlawka330Band1Box0760_5_valid
    · exact cap_relativeHlawka330Band1Box0760_6_valid
    · exact cap_relativeHlawka330Band1Box0760_7_valid
    · exact cap_relativeHlawka330Band1Box0760_8_valid
    · exact cap_relativeHlawka330Band1Box0760_9_valid
    · exact cap_relativeHlawka330Band1Box0760_10_valid
    · exact cap_relativeHlawka330Band1Box0760_11_valid
    · exact cap_relativeHlawka330Band1Box0760_12_valid
    · exact cap_relativeHlawka330Band1Box0760_13_valid
    · exact cap_relativeHlawka330Band1Box0760_14_valid
  have hExtra : model_relativeHlawka330Band1Box0760.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0760.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0760,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0760.signs i (model_relativeHlawka330Band1Box0760.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0760 p (271/80 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridRelative17d5n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative17d5n128,support_relativeHlawka330Band1Box0760,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0760 valid_relativeHlawka330Band1Box0760
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (271/80 : ℝ)≤p) (hb : p≤(17/5 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0760 p ha hb X h he ht

#print axioms solution
