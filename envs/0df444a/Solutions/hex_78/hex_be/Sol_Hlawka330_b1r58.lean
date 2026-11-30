-- Prove2me | solution 1 for Hlawka330.b1r58
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:53:57.36224+00:00
-- url     : https://prove2.me/submissions/fbc2d8ab-3c34-4cc6-becc-a7dd55da29c4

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (27/8 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (455975716821/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (78377701891/500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2455975716821/2000000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2455975716821/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(27/8:ℚ)) ⟨2455975716821, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (553897304877/400000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(553897304877/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(27/8:ℚ)) ⟨553897304877, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (27/8 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(13864681/11306250:ℚ),(54502873/25125000:ℚ),(720403/1000000:ℚ),(455975716821/2000000000000:ℚ),(78377701891/500000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0580_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0580_0_valid : cap_relativeHlawka330Band1Box0580_0.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0580_0) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0580_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(212203/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0580_1_valid : cap_relativeHlawka330Band1Box0580_1.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0580_1) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0580_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(247859/12500000:ℚ),(212069/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0580_2_valid : cap_relativeHlawka330Band1Box0580_2.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0580_2) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0580_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9955762673881/10000000000000:ℚ),(1981629/100000000:ℚ),(1981629/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0580_3_valid : cap_relativeHlawka330Band1Box0580_3.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0580_3) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0580_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(247859/12500000:ℚ),(1096849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0580_4_valid : cap_relativeHlawka330Band1Box0580_4.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0580_4) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0580_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(212203/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0580_5_valid : cap_relativeHlawka330Band1Box0580_5.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0580_5) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0580_6 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9965022198881/10000000000000:ℚ),(1240867/100000000:ℚ),(1981629/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0580_6_valid : cap_relativeHlawka330Band1Box0580_6.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0580_6) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(2199172573/625000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(2199172573/625000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0580_7 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9937288951221/10000000000000:ℚ),(340299/12500000:ℚ),(1978001/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0580_7_valid : cap_relativeHlawka330Band1Box0580_7.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0580_7) (p:=(27/8:ℚ)) (caps:=![⟨(2199172573/625000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(2199172573/625000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0580_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(212069/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0580_8_valid : cap_relativeHlawka330Band1Box0580_8.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0580_8) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0580 : ChartReplay 128 92 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative17d5n128 (by decide) (17/12:ℚ) 306537765827536995361115399119250960521816382844819152318418371891913657855892270946898546143564324115620412077793569707482179995612059410198347833288177429429063827854098844265933831914464805174640542297083951575519466371086589929126668129068000327349309259118794742694686808407936395629577726075830055384595638605027231533089341218884156030700546313523788559495846733264832757963562372906344961880534114798412336314149303336594701804882295697324889259546116229842331006146473125281705473267385162350852238102851431496394280133626489429482369395953140322593723756933506312491103694336588121636022177995598438467686310843304992078244956997181864275695059786999844512266354432148438694531825684446286714382009205225902561032885403593088858012689185504860164108681430563964733207922256758751461546491339249940058463959887588914575863794300397560638149247613646499436542758148397468988282044876908969117093653124115558943381162501978727501996446258108194487900322101566861563449718041429556216967217221244063932897595108448087620343618470123332510417452337934534432775850311226278946984709604170226083426094976817090836470133936626127012668697655203664071571059578191264782839894876155345154789646884130273654686168883507925867648161308398693088704145759955448941846348692716982255000165375357538418321657688535331320205298933752559695581807384183318490339498133852760229920025095852674864964273608856527493637097556345158511301163599110852169342754188322260592924090154201249090608166117060648384229710522970011780369873225220298392181100451508266793832915180536260763692781091189834659650686124969741430560795551519906977484397966600845657062219495750929671272662113229223298280857810485076548128276391788242993295391076835427982341390336169418109326753706145786614498421725840305550873587191280465769810932110470113218346221465876983218622592999403063239455500255479172186561299835983172938293355660596350420230454862433751646561624865954826672708819020933706512345786088121275986942125163886710692875436591985123127245250986474760612942078756959872184234910977999981771407121533065573958137675925523530544634537319995964930414579857348454821233688604829216615665973497241971169067854158353378786272510397793541138912143888185009622340519162223023000195171443671813093705894856420441192790095651209511204222641728445109017731426356839028941472772261823486036537733013375691159861646 j.val
  caps := ![cap_relativeHlawka330Band1Box0580_0,cap_relativeHlawka330Band1Box0580_1,cap_relativeHlawka330Band1Box0580_2,cap_relativeHlawka330Band1Box0580_3,cap_relativeHlawka330Band1Box0580_4,cap_relativeHlawka330Band1Box0580_5,cap_relativeHlawka330Band1Box0580_6,cap_relativeHlawka330Band1Box0580_7,cap_relativeHlawka330Band1Box0580_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0580_0 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3775837797795196962361723618580981525336584180005510932368887645902763673572653425950406944514080883010988955005097519326790595290854850075039790947111102586766692265188012579508103699827059554846893371246958397288127185376400723116824869125697792 (-437063055385042637869681/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0580_1 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3774203066334954813597672761054915754786335735292300974040257558380180797403457793261708311989278507483923479451189323711050459120342847331630435791577535736395842159126893166880117560027430105714003795700187763298127290993346224566475045780009216 (-436873830958268089036741/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0580_2 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3783263569555738193245740846428923028796190043801049574061489964492102467812128486990271118000965791018001653073743858002162772869405582005029427776698921973174622523053838637473593206153759646951991192261486346155058837343079248891391760483692800 (-87584521826522937922787/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0580_3 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3782768573671822702879164666354845666246219925155065653910042693600641223623808274975434841690530477386184141796642765450915483622390420123909117547695851152616044982736971789560816782654169206912634268707949063122202231648854126533916249279750273 (-218932656524395271823227/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0580_4 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3783030241144450695110068432555023260120774909283921421952546865168584976150071347698216617442480006831070204163305266177473389806408268890608910975135275709195736850019231023980651545439135508156620715841535971961971158623396586625151553836101892 (-437895599344422596929981/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0580_5 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3782753857155593533676886062559415504075886544209319766328090739470443477163156114069962873606759285529733682882770643317451855182847217717080343400491276140492752051070791270500776089044513553567724202674156144821240706337369093833728950786224257 (-87572722839883897748699/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0580_6 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3781011056977062327407507878266581523989777067904407455475552770771128119724329151687134387097821086323555810701740236748005492043269166573144344120006250781965779533669102867804912474668383061464555849206569132991942202666938080857549377430302977 (-87532374269463287806199/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0580_7 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3783116326252655682945215821919849968979017001798187453694516732597684390766701690030007403512312465000214769151044258199746135086408597733880645868292282037113155005559666280069304402138632902935203867411068412261448587571719963391667318797316357 (-437905559607894047975563/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0580_8 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3781825935225236685055110350216857524651961049873664598746456063134736989301524810937202444527799264296528460395789093162617571570343191564297097033325477829418883294667053005232312651975291115809701531023111724595461436889701535293170950239367429 (-437756197987272013017481/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0580_9 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3783082282913344074408820772429884512283568666483049144798023960851064961483081425088607037943324769716868434071649468406682861895759772776447302469271358645453883817342513813076930655696576554466951960492197649477600079891514919999562958851588225 (-27368851707888872048923/6281250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0580_10 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3781811948023086849723211075926914757238208687006325479875910172751946087582506453202284084689545748815919547599343772070336467225343584660770876280092950543187377279508609697741096355384099434337021959703810649875098585694728593653967932312346753 (-109438644658676929722277/25125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0580_11 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3781875867192688997708641913030831867179415805784705574113071864130651288825751960306934887516313403068333031723783531000980137735708245319765394566172025497204152103173520920199814224585303184095900339532121744138928410368210438957446019270783236 (-437761979403631251700249/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0580_12 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3782153553528115214491140475028179010622209080320975438704201121376340163467680535153899656857857335663160184944692509872751941514712757268673416757374068842503683508972812476002937825980380467486998676143306124138005161071012397415462181434503428 (-437794121026424178287749/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0580_13 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3783184959916838003269558380924920108349545719448845948881227515577897921249680526214295590295154842043139743476506971828372159380952943822805147554159014200894060634285947796506226476865526144392682374426898238636903359338192816304855270093697282 (-54739189118182604007221/12562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0580_14 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3782062102752045603490278553827718709003145191345181868970101627139911904896045542697168075505294647590227589259358924904644309015745196493371976773757801196291548374662909130481033046707644957816120190677696800275691106000026009368986584021778563 (-109445882252292068247277/25125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0580_15 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3783275629284966779146759096341183943425581011112807668696718331318550792658827542553523633975640377996473406861492567694751919140355545404289213820283187680798808841915353337903722876435059328322928508197970664750716326735927009250301465127760131 (-437924001750553301777443/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0580_16 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3782368596993575129535160095980613535264772716339425551774776461374206185105975552925760655820863883041430007116217567937486333690232717716818490244524540250953961274783207875614798957896638624650597762119115601507297275753438710508796402004865283 (-437819014118380215133783/100500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0580 : ChartTree 92 9 :=
  .split 1 false
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band1Box0580_0)
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band1Box0580_1)
        (.leaf leaf_relativeHlawka330Band1Box0580_2)))
    (.split 2 false
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0580_3)
        (.leaf leaf_relativeHlawka330Band1Box0580_4))
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0580_5)
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band1Box0580_6)
            (.split 0 true
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band1Box0580_7)
                (.leaf leaf_relativeHlawka330Band1Box0580_8))
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band1Box0580_9)
                (.leaf leaf_relativeHlawka330Band1Box0580_10)))))
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band1Box0580_11)
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0580_12)
            (.split 0 true
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band1Box0580_13)
                (.leaf leaf_relativeHlawka330Band1Box0580_14))
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band1Box0580_15)
                (.leaf leaf_relativeHlawka330Band1Box0580_16)))))))

private def supportIndex_relativeHlawka330Band1Box0580 {n : ℕ} (start : ℕ) (h : start+n≤92)
    (j : Fin n) : Fin 92 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0580_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0580.support (supportIndex_relativeHlawka330Band1Box0580 0 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0580_through92 : ∀ j : Fin 28, ((model_relativeHlawka330Band1Box0580.support (supportIndex_relativeHlawka330Band1Box0580 64 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0580 : ∀ j, ((model_relativeHlawka330Band1Box0580.support j).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0580 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0580_through64 a
    rwa [hEq] at hValid
  by_cases ht92 : j.val<92
  · let a : Fin 28 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0580 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0580_through92 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0580_0_valid : leaf_relativeHlawka330Band1Box0580_0.Valid model_relativeHlawka330Band1Box0580 (((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0580_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0580_1_valid : leaf_relativeHlawka330Band1Box0580_1.Valid model_relativeHlawka330Band1Box0580 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_relativeHlawka330Band1Box0580_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0580_2_valid : leaf_relativeHlawka330Band1Box0580_2.Valid model_relativeHlawka330Band1Box0580 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0580_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0580_3_valid : leaf_relativeHlawka330Band1Box0580_3.Valid model_relativeHlawka330Band1Box0580 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0580_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0580_4_valid : leaf_relativeHlawka330Band1Box0580_4.Valid model_relativeHlawka330Band1Box0580 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0580_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0580_5_valid : leaf_relativeHlawka330Band1Box0580_5.Valid model_relativeHlawka330Band1Box0580 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0580_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0580_6_valid : leaf_relativeHlawka330Band1Box0580_6.Valid model_relativeHlawka330Band1Box0580 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band1Box0580_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0580_7_valid : leaf_relativeHlawka330Band1Box0580_7.Valid model_relativeHlawka330Band1Box0580 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0580_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0580_8_valid : leaf_relativeHlawka330Band1Box0580_8.Valid model_relativeHlawka330Band1Box0580 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0580_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0580_9_valid : leaf_relativeHlawka330Band1Box0580_9.Valid model_relativeHlawka330Band1Box0580 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0580_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0580_10_valid : leaf_relativeHlawka330Band1Box0580_10.Valid model_relativeHlawka330Band1Box0580 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0580_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0580_11_valid : leaf_relativeHlawka330Band1Box0580_11.Valid model_relativeHlawka330Band1Box0580 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band1Box0580_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0580_12_valid : leaf_relativeHlawka330Band1Box0580_12.Valid model_relativeHlawka330Band1Box0580 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band1Box0580_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0580_13_valid : leaf_relativeHlawka330Band1Box0580_13.Valid model_relativeHlawka330Band1Box0580 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0580_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0580_14_valid : leaf_relativeHlawka330Band1Box0580_14.Valid model_relativeHlawka330Band1Box0580 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0580_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0580_15_valid : leaf_relativeHlawka330Band1Box0580_15.Valid model_relativeHlawka330Band1Box0580 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0580_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0580_16_valid : leaf_relativeHlawka330Band1Box0580_16.Valid model_relativeHlawka330Band1Box0580 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0580) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0580_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0580 : tree_relativeHlawka330Band1Box0580.Valid model_relativeHlawka330Band1Box0580 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band1Box0580_0_valid,⟨leaf_relativeHlawka330Band1Box0580_1_valid,leaf_relativeHlawka330Band1Box0580_2_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0580_3_valid,leaf_relativeHlawka330Band1Box0580_4_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0580_5_valid,⟨leaf_relativeHlawka330Band1Box0580_6_valid,⟨⟨leaf_relativeHlawka330Band1Box0580_7_valid,leaf_relativeHlawka330Band1Box0580_8_valid⟩,⟨leaf_relativeHlawka330Band1Box0580_9_valid,leaf_relativeHlawka330Band1Box0580_10_valid⟩⟩⟩⟩,⟨leaf_relativeHlawka330Band1Box0580_11_valid,⟨leaf_relativeHlawka330Band1Box0580_12_valid,⟨⟨leaf_relativeHlawka330Band1Box0580_13_valid,leaf_relativeHlawka330Band1Box0580_14_valid⟩,⟨leaf_relativeHlawka330Band1Box0580_15_valid,leaf_relativeHlawka330Band1Box0580_16_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0580 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0580.orders model_relativeHlawka330Band1Box0580.signs := by
    simpa only [model_relativeHlawka330Band1Box0580,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0580.orders model_relativeHlawka330Band1Box0580.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0580.orders model_relativeHlawka330Band1Box0580.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0580.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0580_0_valid
    · exact cap_relativeHlawka330Band1Box0580_1_valid
    · exact cap_relativeHlawka330Band1Box0580_2_valid
    · exact cap_relativeHlawka330Band1Box0580_3_valid
    · exact cap_relativeHlawka330Band1Box0580_4_valid
    · exact cap_relativeHlawka330Band1Box0580_5_valid
    · exact cap_relativeHlawka330Band1Box0580_6_valid
    · exact cap_relativeHlawka330Band1Box0580_7_valid
    · exact cap_relativeHlawka330Band1Box0580_8_valid
  have hExtra : model_relativeHlawka330Band1Box0580.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0580.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0580,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0580.signs i (model_relativeHlawka330Band1Box0580.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0580 p (27/8 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridRelative17d5n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative17d5n128,support_relativeHlawka330Band1Box0580,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0580 valid_relativeHlawka330Band1Box0580
private def cap_relativeHlawka330Band1Box0581_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0581_3_valid : cap_relativeHlawka330Band1Box0581_3.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0581_3) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0581_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(1096849/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0581_5_valid : cap_relativeHlawka330Band1Box0581_5.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0581_5) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0581 : ChartReplay 128 98 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative17d5n128 (by decide) (17/12:ℚ) 34597842497877783108876311599167626096223960816590534938419063640005095230152761153737071099455393218150344442861447427635083258100334086802946806282441783536959853579000970461535744648341391010268586529989924564587501940049002438336673640764125898177176262144572037048032549368711585262230108264373677472393224049311442531748255178901689754984523787498186125212578853148220455771614318951487198997353232664867171632774669508852705436534144757481236648880308678230123467721604519219592079327784986242234113762108595128697739421307522295477407388991769606581599669070795104169564372305146429407290061393548440695028674206695835180985639443945554082457811900313379586581056034986055964035329966047517154650833110559038474911842597717382377619532564876353827831588762113971674906904058542539946858433610844547011119407451529707407057208139737390245892546127022870128779463400671205769574336184472027686848871655025370166835280078677307178329363649976072717645142181641049230493515479333057300888032831789041882989373844085560939202949388825435536565601540470324703924475375626718008313139375572669798994277366971847839755106751103099141114354384303393384605153329875742021915496153603961719663137353077102300116321188691612708453640855885614253876796429001193296037964197822521744484804173959874995483967015542629994076130010524256829180478904610942902264652784187144762497575276679072992195904937432096474049763944266463292329172639308544339314176703843528915380989249169905551893709671149413916322836675618867648033952062411406370187494174382314689036748690058228167590530984457761105843062656157723178185013517903294262952219786192503341518762793308538218242344405389958766939461080299148389777908908869809828749915852089751278091710586223202122747305839867305818628694344669626308431344393305346699415035358859700077568538868940169799667455112259992548870679056872827101880171068939985827215496487569419408189543658142936827391790821126035800945388562968297108999109316175459691835512999677578762855316005562932346424127545780101523161358290258435946138079319799253023253807663748927514334414177252148899645341763273469086479640342896269179049606216726638481718206172116564716012544912377457774369148208182462622299070823613270499031628966148351987466363549598911407113857010282769269847914719495492580077429032998161513591442264528703600822909500156778191123256290043528004406452770165761106334504823648729762905640406779132233767597810177808838940954468818214197796419489654994847728829375539366879900941276622558952936547983650307065 j.val
  caps := ![cap_relativeHlawka330Band1Box0580_5,cap_relativeHlawka330Band1Box0580_1,cap_relativeHlawka330Band1Box0580_2,cap_relativeHlawka330Band1Box0581_3,cap_relativeHlawka330Band1Box0580_4,cap_relativeHlawka330Band1Box0581_5,cap_relativeHlawka330Band1Box0580_8,cap_relativeHlawka330Band1Box0580_3]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0581_0 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3782048219737620251065087714815713166739589498128935546858247743645055586947428872237626467202315461055103373971148795302247207721225293809418301417644023936390699199814308499984834378351157901187057239127565965910346920402136627991747277858238595 (-437781930475734515704429/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_1 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3782047959268307107191275349140529876127787107203644209064811198574736645371873505020141375419303859381952428149035801307022532953654288028659715348239413394592756484653912003236562136528653684088838761128301469706120956476713901887415994167931008 (-218890951674416608081757/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_2 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3781952262842422745692987373817772353784454014229661170694595011698693196054719304292672727637238650319892465387725943598513416796881044383506515459408127410584516123345411139519874247456143239189043458525923649504537167862760795166014919313526913 (-109442705489556371197207/25125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_3 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3781952054466971091251061041613812121777530943305639711659094443146021632434972607801355188749119110859345377326028372821933166156012722181109218827608715353594559498604625981984498511511376983779356296436716128956247594669958601673120053392175232 (-218885399092960630006757/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_4 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3770768179353286525136472444217638318605892374391013676912958288735757382592500650436335164547763784035514594223604589730348355460335199927152317865393290009049226088926093845364493838062779326172080744158653319979606738596099829305249430315053187 (-87295247088353830065287/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_5 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3781941739882145705389094377485579782807719488143730339735859353561934894980598113151585089265811786520665759719428890511935948522475957806270926434521219414019968371215738655087555756164584861531154256537426297199747245860568943028018623557468291 (-437769598923357663368809/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_6 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3781941479412832077981513944655507696566505502698396080600307085260799044148054182529985352165907118446832412316217475618283031458097499566810990366581875410807948958145706286180263359773759147245239192657807430136540386269767520528706676317433984 (-437769571225002862340287/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_7 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3770407351212901123786152186425904009759499979483645591445421355932771804287340863462985128578369188994425402418495266253217144462436631462393245318462964869066033675267173234502341781398892394871329253366294106529242657008402465999074018470469763 (-54554307749413044262901/12562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_8 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3782063795802584629995430845629515091519519014789226191153317040532960573235081050039025069415120782054458028582562492541032256689258136353908515355083664294476095680133955686035170555027282633963501207057228465031222710947149069867910572852379777 (-87556745592291749425823/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_9 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3781960754142051447046124169922262619868311564749732276545968044337342055553928672955762210309904613319529427777595188567395352030849822368171236629672640443701797645752629011934511204968290166923401050653973945904097817288146164691206611827032193 (-437771801459753428790287/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_10 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3782752658996750657412857351985310096112865264199606407000987371415968809551486998682361277809911695232537377706944357511786596754052565116819814703502888482690698553126351379098060224008574546969890691573915765325563436180047300470344255882604807 (-218931733450373938591541/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_11 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3773919467346106502882769250570105712819142017468372935202111093207437782837623998917250627838170502272838936276742778487344817318970037840305669017248901479972716820643378550487541655825201476106550504219629270117532355937897344234003304291971335 (-54605126108882546325971/12562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_12 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3782876798671699973392788224704887102937210778283173734256827502742479524069912294604860906650848104905499109950310926213026988250079958623436077413161798597087209343625428562991812112745272812736980277740278310808714462183948468880154914469654791 (-437877838079145518023369/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_13 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3775861552596614082847628767324086679110423032989630422857705818774014466107121116300306607383730745195154594558089362960309383186724733482097294509875025819481938037359419267857471235491095537299241987934406309574703487834622900810239000303841543 (-54633225961776462638471/12562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_14 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3779831834252766695810047733201834994858605115518690072932871027011667934095573309932007889317541348309926425641557819918028349793575426458100633165907841210580966028086693623460221774138757373169116747688492426748828275569319178993077678488629509 (-8750507532883282937/2010000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_15 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3781944005965174979985234331726481858444993604424433805624390549169297604391367592511049861154459582511539187028939237445730020937923111769275730042906978865723863458923775348713864731356335567737580460998771999879295107211995508970867609842368641 (-54721233133114932300401/12562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_16 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3783250103292215430380601219277976865335259597969986885948839742746645835353373252949062399486048477377838452803548127893817826431874539018300298924864896894654564234631993045681845020790870200701908757928963061167854864586328223335893826645995783 (-218960526077693791248731/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_17 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3776355324274755543012908434412940837404090988730243781807551316568146631179600952849957820552024181330570050830400895118540183864109673310388993844519760903658658361500160471894882632019860660233281166108633220850837361801926913765370329830994183 (-437122960591045262577787/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0581_18 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3779139871473767401087088237250350355949200042406168176994043751638967776386209493054987546568670522914042036961409271703964365481666233808080870938885662299600252665711183974008977821157590122193148639917544281180122061472456415284858059811664133 (-218722641457791439004981/50250000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0581 : ChartTree 98 8 :=
  .split 0 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0581_0)
            (.leaf leaf_relativeHlawka330Band1Box0581_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0581_2)
            (.leaf leaf_relativeHlawka330Band1Box0581_3)))
        (.leaf leaf_relativeHlawka330Band1Box0581_4))
      (.split 2 false
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band1Box0581_5)
          (.leaf leaf_relativeHlawka330Band1Box0581_6))
        (.leaf leaf_relativeHlawka330Band1Box0581_7)))
    (.split 1 true
      (.split 2 true
        (.split 0 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0581_8)
            (.leaf leaf_relativeHlawka330Band1Box0581_9))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0581_10)
              (.leaf leaf_relativeHlawka330Band1Box0581_11))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0581_12)
              (.leaf leaf_relativeHlawka330Band1Box0581_13))))
        (.leaf leaf_relativeHlawka330Band1Box0581_14))
      (.split 2 false
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band1Box0581_15)
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0581_16)
            (.leaf leaf_relativeHlawka330Band1Box0581_17)))
        (.leaf leaf_relativeHlawka330Band1Box0581_18)))

private def supportIndex_relativeHlawka330Band1Box0581 {n : ℕ} (start : ℕ) (h : start+n≤98)
    (j : Fin n) : Fin 98 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0581_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0581.support (supportIndex_relativeHlawka330Band1Box0581 0 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0581_through98 : ∀ j : Fin 34, ((model_relativeHlawka330Band1Box0581.support (supportIndex_relativeHlawka330Band1Box0581 64 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0581 : ∀ j, ((model_relativeHlawka330Band1Box0581.support j).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0581 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0581_through64 a
    rwa [hEq] at hValid
  by_cases ht98 : j.val<98
  · let a : Fin 34 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0581 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0581_through98 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0581_0_valid : leaf_relativeHlawka330Band1Box0581_0.Valid model_relativeHlawka330Band1Box0581 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0581_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_1_valid : leaf_relativeHlawka330Band1Box0581_1.Valid model_relativeHlawka330Band1Box0581 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0581_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_2_valid : leaf_relativeHlawka330Band1Box0581_2.Valid model_relativeHlawka330Band1Box0581 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0581_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_3_valid : leaf_relativeHlawka330Band1Box0581_3.Valid model_relativeHlawka330Band1Box0581 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0581_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_4_valid : leaf_relativeHlawka330Band1Box0581_4.Valid model_relativeHlawka330Band1Box0581 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0581_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_5_valid : leaf_relativeHlawka330Band1Box0581_5.Valid model_relativeHlawka330Band1Box0581 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0581_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_6_valid : leaf_relativeHlawka330Band1Box0581_6.Valid model_relativeHlawka330Band1Box0581 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0581_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_7_valid : leaf_relativeHlawka330Band1Box0581_7.Valid model_relativeHlawka330Band1Box0581 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0581_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_8_valid : leaf_relativeHlawka330Band1Box0581_8.Valid model_relativeHlawka330Band1Box0581 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0581_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_9_valid : leaf_relativeHlawka330Band1Box0581_9.Valid model_relativeHlawka330Band1Box0581 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0581_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_10_valid : leaf_relativeHlawka330Band1Box0581_10.Valid model_relativeHlawka330Band1Box0581 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0581_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_11_valid : leaf_relativeHlawka330Band1Box0581_11.Valid model_relativeHlawka330Band1Box0581 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0581_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_12_valid : leaf_relativeHlawka330Band1Box0581_12.Valid model_relativeHlawka330Band1Box0581 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0581_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_13_valid : leaf_relativeHlawka330Band1Box0581_13.Valid model_relativeHlawka330Band1Box0581 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0581_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_14_valid : leaf_relativeHlawka330Band1Box0581_14.Valid model_relativeHlawka330Band1Box0581 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0581_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_15_valid : leaf_relativeHlawka330Band1Box0581_15.Valid model_relativeHlawka330Band1Box0581 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0581_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_16_valid : leaf_relativeHlawka330Band1Box0581_16.Valid model_relativeHlawka330Band1Box0581 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band1Box0581_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_17_valid : leaf_relativeHlawka330Band1Box0581_17.Valid model_relativeHlawka330Band1Box0581 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0581_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0581_18_valid : leaf_relativeHlawka330Band1Box0581_18.Valid model_relativeHlawka330Band1Box0581 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0581) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0581_18 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0581 : tree_relativeHlawka330Band1Box0581.Valid model_relativeHlawka330Band1Box0581 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0581_0_valid,leaf_relativeHlawka330Band1Box0581_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0581_2_valid,leaf_relativeHlawka330Band1Box0581_3_valid⟩⟩,leaf_relativeHlawka330Band1Box0581_4_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0581_5_valid,leaf_relativeHlawka330Band1Box0581_6_valid⟩,leaf_relativeHlawka330Band1Box0581_7_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0581_8_valid,leaf_relativeHlawka330Band1Box0581_9_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0581_10_valid,leaf_relativeHlawka330Band1Box0581_11_valid⟩,⟨leaf_relativeHlawka330Band1Box0581_12_valid,leaf_relativeHlawka330Band1Box0581_13_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0581_14_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0581_15_valid,⟨leaf_relativeHlawka330Band1Box0581_16_valid,leaf_relativeHlawka330Band1Box0581_17_valid⟩⟩,leaf_relativeHlawka330Band1Box0581_18_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0581 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0581.orders model_relativeHlawka330Band1Box0581.signs := by
    simpa only [model_relativeHlawka330Band1Box0581,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0581.orders model_relativeHlawka330Band1Box0581.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0581.orders model_relativeHlawka330Band1Box0581.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0581.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0580_5_valid
    · exact cap_relativeHlawka330Band1Box0580_1_valid
    · exact cap_relativeHlawka330Band1Box0580_2_valid
    · exact cap_relativeHlawka330Band1Box0581_3_valid
    · exact cap_relativeHlawka330Band1Box0580_4_valid
    · exact cap_relativeHlawka330Band1Box0581_5_valid
    · exact cap_relativeHlawka330Band1Box0580_8_valid
    · exact cap_relativeHlawka330Band1Box0580_3_valid
  have hExtra : model_relativeHlawka330Band1Box0581.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0581.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0581,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0581.signs i (model_relativeHlawka330Band1Box0581.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0581 p (27/8 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridRelative17d5n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative17d5n128,support_relativeHlawka330Band1Box0581,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0581 valid_relativeHlawka330Band1Box0581
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (27/8 : ℝ)≤p) (hb : p≤(17/5 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0580 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0581 p ha hb X h he ht

#print axioms solution
