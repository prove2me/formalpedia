-- Prove2me | solution 1 for Hlawka320.b0r56p93
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:47:16.137813+00:00
-- url     : https://prove2.me/submissions/87592354-1084-4db2-aa86-7ad1c46d2bda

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

def gridExponentsRelative2067d640n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113361512798, 10113361512801), (10227117837717, 10227117837720), (10341267296896, 10341267296899),
  (10455808232381, 10455808232384), (10570739005739, 10570739005742), (10686057997683, 10686057997686), (10801763607706, 10801763607709),
  (10917854253728, 10917854253731), (11034328371746, 11034328371749), (11151184415500, 11151184415503), (11268420856142, 11268420856145),
  (11386036181918, 11386036181921), (11504028897855, 11504028897858), (11622397525455, 11622397525458), (11741140602401, 11741140602404),
  (11860256682269, 11860256682272), (11979744334241, 11979744334244), (12099602142834, 12099602142837), (12219828707631, 12219828707634),
  (12340422643018, 12340422643021), (12461382577930, 12461382577933), (12582707155600, 12582707155603), (12704395033315, 12704395033318),
  (12826444882179, 12826444882182), (12948855386883, 12948855386886), (13071625245473, 13071625245476), (13194753169134, 13194753169137),
  (13318237881968, 13318237881971), (13442078120786, 13442078120789), (13566272634902, 13566272634905), (13690820185926, 13690820185929),
  (13815719547572, 13815719547575), (13940969505461, 13940969505464), (14066568856932, 14066568856935), (14192516410861, 14192516410864),
  (14318810987476, 14318810987479), (14445451418180, 14445451418183), (14572436545382, 14572436545385), (14699765222326, 14699765222329),
  (14827436312920, 14827436312923), (14955448691583, 14955448691586), (15083801243079, 15083801243082), (15212492862364, 15212492862367),
  (15341522454434, 15341522454437), (15470888934174, 15470888934177), (15600591226217, 15600591226220), (15730628264792, 15730628264795),
  (15860998993594, 15860998993597), (15991702365638, 15991702365641), (16122737343132, 16122737343135), (16254102897338, 16254102897341),
  (16385798008447, 16385798008450), (16517821665453, 16517821665456), (16650172866025, 16650172866028), (16782850616387, 16782850616390),
  (16915853931202, 16915853931205), (17049181833448, 17049181833451), (17182833354309, 17182833354312), (17316807533060, 17316807533063),
  (17451103416956, 17451103416959), (17585720061125, 17585720061128), (17720656528461, 17720656528464), (17855911889517, 17855911889520),
  (17991485222409, 17991485222412), (18127375612707, 18127375612710), (18263582153344, 18263582153347), (18400103944515, 18400103944518),
  (18536940093580, 18536940093583), (18674089714978, 18674089714981), (18811551930126, 18811551930129), (18949325867335, 18949325867338),
  (19087410661720, 19087410661723), (19225805455114, 19225805455117), (19364509395980, 19364509395983), (19503521639329, 19503521639332),
  (19642841346638, 19642841346641), (19782467685769, 19782467685772), (19922399830887, 19922399830890), (20062636962385, 20062636962388),
  (20203178266805, 20203178266808), (20344022936766, 20344022936769), (20485170170883, 20485170170886), (20626619173700, 20626619173703),
  (20768369155618, 20768369155621), (20910419332821, 20910419332824), (21052768927208, 21052768927211), (21195417166327, 21195417166330),
  (21338363283305, 21338363283308), (21481606516782, 21481606516785), (21625146110850, 21625146110853), (21768981314985, 21768981314988),
  (21913111383985, 21913111383988), (22057535577909, 22057535577912), (22202253162017, 22202253162020), (22347263406709, 22347263406712),
  (22492565587466, 22492565587469), (22638158984791, 22638158984794), (22784042884155, 22784042884158), (22930216575940, 22930216575943),
  (23076679355380, 23076679355383), (23223430522513, 23223430522516), (23370469382121, 23370469382124), (23517795243683, 23517795243686),
  (23665407421319, 23665407421322), (23813305233740, 23813305233743), (23961488004198, 23961488004201), (24109955060438, 24109955060441),
  (24258705734647, 24258705734650), (24407739363404, 24407739363407), (24557055287640, 24557055287643), (24706652852581, 24706652852584),
  (24856531407713, 24856531407716), (25006690306727, 25006690306730), (25157128907481, 25157128907484), (25307846571953, 25307846571956),
  (25458842666199, 25458842666202), (25610116560309, 25610116560312), (25761667628367, 25761667628370), (25913495248406, 25913495248409),
  (26065598802371, 26065598802374), (26217977676077, 26217977676080), (26370631259170, 26370631259173), (26523558945086, 26523558945089),
  (26676760131015, 26676760131018), (26830234217860, 26830234217863), (26983980610203, 26983980610206), (27137998716265, 27137998716268),
  (27292287947872, 27292287947875)
]

def supportGridRelative2067d640n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative2067d640n128[i.val]!⟩

theorem supportGridValidRelative2067d640n128 : supportGridRelative2067d640n128.Valid (2067/1427:ℚ) (2067/1427:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1033/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (598790973647/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1658881654123/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3098790973647/2500000000000 : ℝ) ^ (1033/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3098790973647/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(1033/320:ℚ)) ⟨3098790973647, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14054045548711/10000000000000 : ℝ) ^ (1033/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14054045548711/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1033/320:ℚ)) ⟨14054045548711, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1033/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(60576233/51650000:ℚ),(147685887/64562500:ℚ),(709413/1000000:ℚ),(598790973647/2500000000000:ℚ),(1658881654123/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560930_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16071/25000000:ℚ),(18817/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560930_0_valid : cap_relativeHlawka320Band0BoxCap560930_0.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560930_0) (p:=(1033/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(1297030477/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1297030477/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560930_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18817/6250000:ℚ),(18817/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560930_1_valid : cap_relativeHlawka320Band0BoxCap560930_1.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560930_1) (p:=(1033/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560930_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999704014859/1000000000000:ℚ),(26893/5000000:ℚ),(60209/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560930_2_valid : cap_relativeHlawka320Band0BoxCap560930_2.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560930_2) (p:=(1033/320:ℚ)) (caps:=![⟨(1297030477/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1297030477/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560930_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(999704014859/1000000000000:ℚ),(26893/5000000:ℚ),(32139/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560930_3_valid : cap_relativeHlawka320Band0BoxCap560930_3.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560930_3) (p:=(1033/320:ℚ)) (caps:=![⟨(1297030477/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1297030477/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560930_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4997040429797/5000000000000:ℚ),(134453/25000000:ℚ),(134453/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560930_4_valid : cap_relativeHlawka320Band0BoxCap560930_4.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560930_4) (p:=(1033/320:ℚ)) (caps:=![⟨(1297030477/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩,⟨(1297030477/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560930_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(997238488609/1000000000000:ℚ),(15041/5000000:ℚ),(2510281/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560930_5_valid : cap_relativeHlawka320Band0BoxCap560930_5.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560930_5) (p:=(1033/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(22777449171/2000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(22777449171/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560930_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(997238488609/1000000000000:ℚ),(2510281/100000000:ℚ),(15041/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560930_6_valid : cap_relativeHlawka320Band0BoxCap560930_6.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560930_6) (p:=(1033/320:ℚ)) (caps:=![⟨(12153815401/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(22777449171/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22777449171/2000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560930_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000009401/10000000000000:ℚ),(18817/6250000:ℚ),(351419/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560930_7_valid : cap_relativeHlawka320Band0BoxCap560930_7.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560930_7) (p:=(1033/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(22777449171/2000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(22777449171/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560930_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000009401/10000000000000:ℚ),(351419/25000000:ℚ),(18817/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560930_8_valid : cap_relativeHlawka320Band0BoxCap560930_8.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560930_8) (p:=(1033/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(22777449171/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22777449171/2000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560930_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1994476977361/2000000000000:ℚ),(2510281/100000000:ℚ),(280901/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560930_9_valid : cap_relativeHlawka320Band0BoxCap560930_9.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560930_9) (p:=(1033/320:ℚ)) (caps:=![⟨(12153815401/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(22777449171/2000000000000:ℚ)⟩,⟨(22777449171/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22777449171/2000000000000:ℚ),(22777449171/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560930_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1994476977361/2000000000000:ℚ),(280901/20000000:ℚ),(2510281/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560930_10_valid : cap_relativeHlawka320Band0BoxCap560930_10.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560930_10) (p:=(1033/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(22777449171/2000000000000:ℚ)⟩,⟨(22777449171/2000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(22777449171/2000000000000:ℚ),(22777449171/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560930_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000009401/10000000000000:ℚ),(351419/25000000:ℚ),(351419/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560930_11_valid : cap_relativeHlawka320Band0BoxCap560930_11.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560930_11) (p:=(1033/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(22777449171/2000000000000:ℚ)⟩,⟨(22777449171/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22777449171/2000000000000:ℚ),(22777449171/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560930 : ChartReplay 128 98 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2067d640n128 (by decide) (2067/1427:ℚ) 31113854717486796940583136015397441355896056248816797925793807038656870212713041394153059252710367435141700213818060675694372718597614686343148096196370952981924705992140142834844815833710531949718738475887789615875502211855919828888679864982628533470742773079823830419333917355384877223961406342950971585025238819643671758152092800017586783742996925301370679059000953096847200866830400925380044076403654459313385392288607334371084468780255215010405015179271799289638379674046940098657171221685401513573087268080144449885487124280566835316963822631486394165934372984527240144770414193461507796200567908059048733090822234941769254751671490414003678833819277424241740967486227668380590292512041811428994313259659452216060444849919259454247755203193757636530267735203165181660302234975410723973818913333163425350096058152592968282272227767046341070833380915189453350588126694433113511664106904670716450946955946600755066180861439843735465049530496797812112079053380100200436762602246501924599063952917166689673370774595219072383194518867529808461977979133127937583082006644794350706259738623666299852049730092238541870562526896089665612096998117104378319927345438213726278858737864749645260642823600950937670635503405573093922180374127612705672085003523251034429406257254669723337218079116910056433741450794224416096719454337786629212152550525500215162487941348646505407659381214461233994394501311870688535562167681646080384487832391587270100669530370583330578577101833250717075442059307953892521784149905317440191992483015705687728773793995061373390209523703561898375192530812196964387315534692758694442534939849832152791791606506669935171474169177969233870766923678947077838055086545591252621343873291006787412252995048592371666354426860688293743262599894152300877326575231462263406226058408035337855267137386635391059594908997046417679789951441527814092985123035375535873564093049898768558613761123238221870630611825039026057918601131232040681140666854009422157049608069745645491288664442186789505897741726721845350763995131224655394007542823185987997668639607163689031855670535702333639456539040785434204968956432256148488413321285686477242245780101159876977943882807734515807417711008146386226232719022589716196977162152268500310579785506556553718619271668443227725557133549936609869483415967744851586704520654804040606391679578224820802465581352253403404727866231798066760445936604664710569383126244292813264693852292969568810977999980996676475177929694864546477739234591307330901726775618394111815028782283567357523754633945773735072 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560930_0,cap_relativeHlawka320Band0BoxCap560930_1,cap_relativeHlawka320Band0BoxCap560930_2,cap_relativeHlawka320Band0BoxCap560930_3,cap_relativeHlawka320Band0BoxCap560930_4,cap_relativeHlawka320Band0BoxCap560930_5,cap_relativeHlawka320Band0BoxCap560930_6,cap_relativeHlawka320Band0BoxCap560930_7,cap_relativeHlawka320Band0BoxCap560930_8,cap_relativeHlawka320Band0BoxCap560930_9,cap_relativeHlawka320Band0BoxCap560930_10,cap_relativeHlawka320Band0BoxCap560930_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560930_0 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3504764934528254026024558002950927139855227916678241682400087919466346228292319782726580919800485423925198742337531802379588850864018264867745133568433609875901926549202201071832699480701078895741751025600505702642300123074690018895653538504261761 (-41698834978296841197/10330000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_1 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3504821742885590821637765515524525803770843885356944358252369521042143724589679369792627530789083245370159908216545658470940642684133965047334939268528096734881489153875552079288353503703054100437473805212822073928200954212124752742142711915188353 (-416995102015980437276379/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_2 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3504913714600288240642294247473186802315808409360678881269199446217523310021373238250719187655422876784919610494988229147737466091145925263304223346388013608856769706233715763110433886501736286560112669114357091211381428094221067960555853386789122 (-417006047991108474746379/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_3 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3504671946983233645368937194312613879867565962677782857974095963758406944973276173701822774389711560426248630751324964771685042049037057025287423767692183093539532842770126983939754485265090490674601674401607893091835763326405096252956439072276611 (-41697728216900340571671/10330000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_4 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3504918950033495143291204845269906034341222903783042387332639619501446988250213297471427776950825823484728783656682589767362265208719477645566590826094972592587452380903914157708528856258138623169455572353236107836065849794095928260226839064523012 (-417006671837387989161993/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_5 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3504768034113088012930642804059779452508169424011191239247114328760539470299191769525620920260138866611452311402891524481726905996577739306000362717964325187427219017929709136288815760304773249712656243391895802765718882361996701184552790185422979 (-41698872006503438889/10330000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_6 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3504917022560572619708174440702498422154626335671636771288563588939521531351337232651990211979003424668750396108223128895354292449161738838655504547119245529527745057924384254042175842068642311319488374260287652254381141039739807613268402822885636 (-208503223946582022567807/51650000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_7 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3504772071387451711088060990501103406360723357495621466951782484081043623316378353198920543588017570700195172701045879254519169306261987639234566900815794980447000925748531913196561633784241496375500823535264906915707855186901646870808682738819203 (-20849459574212914140171/5165000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_8 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3504711199708820222363186663950553667314715189162763709605562065436482474868017979811972329114793840238984402259433904182182923643110250677210673475298199364334076243621378601749814239492711492063317690431736681529480211815815522906910193136087300 (-41698194846173960131671/10330000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_9 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3504814475791735674353659860324610103582826360910031143034959948849395291496472778687372556833249829593237739798596342034180385770218746031202788349207510390612968573343395783093739979390483966174554236550760546832752302229948158340302883584913668 (-104248558342094823714693/25825000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_10 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3499093032892079930425420577210295688116163210367202596549987608839766498473433585881543532926236792164874746856318894072658025368910554315789245916678978959407118442912473456866614572744234457110996389993492586612761736113111073180333694965428481 (-416313519224837266923879/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_11 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3501311163521336336845654798270602231947603589050944191716141498592300359831503416251277122772033121812517033361743126836817746170809900365609035930720211249979915962740096507844332368908341189201571531439098226082119084922771466856467270827684097 (-416577434537192974149669/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_12 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3504393270864415214024318825047099197387358079146984838052762626893012213990348792188642303965093030029548240334828460633510096071995397938608145750784495439539125942733443239772393566394294325767556078504857290829784394877087189389235844643180672 (-416944124539286080168269/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_13 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3500358497006169880734738266385820476290239080790439780940400171519701352504520152547060385585689694197573580336447836517279546149949467778033323187892467992340525821094217063175262261526984930341231780892038351383684394990458077721855210928296064 (-416464076813318106172479/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_14 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3504187421965731498392430737321241041040099297611373363839563211880820113416292801072527447137762542527051971702824040848881150789165891647822147313737765173839045319733601500410039237231162488564006942933645471887785990313195189338333048298975496 (-20845981868245435401/5165000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_15 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3502635415559547599770173356630379065048471817916502446833700366950120762027555837368740697372419645747187082845796711154315938014200233882756874737384234132308491592013641073207398166593727158907342673099745136284716672036674855523940281680834824 (-416734977806329718098269/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_16 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3504033406460491122658801082397438225771853886478585308559100260530537142306735717310875213295365771028788564933628818920934250537771548636691243772004234727444583926670649707468773882396114505128746315910748735402103219684546502232895067059654786 (-83380261553366848810491/20660000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_17 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3497627919048974058210814765107325820618280111220142979341158887917557515344681671315864875512923959139220658798032890603724203766084141755460911253096942493546010698309655048821000734907454318268266238239614985844301515525625729021184918045708418 (-41613920741550320702421/10330000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_18 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3499605714642402055891195076570044675196433774164622565037835774952724696755662461815266941452314663669176166450694871791267420997025242494099045400919842094186593323246319680137224711479400909760104737593261786848336105236023961469745028886945922 (-83274902603910559831509/20660000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560930_19 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3500100580291660743641272746647902963928490851086760526412793131757275496974899677215795496248899361985521760009136818182435643576488452765268159624886775115457440844440623170720954369038814521500959670978290300266331311507435180551756789740912770 (-83286679452458293312491/20660000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560930 : ChartTree 98 12 :=
  .split 0 true
    (.split 1 true
      (.split 2 false
        (.split 0 false
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560930_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560930_1))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560930_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560930_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560930_4)))
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560930_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560930_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560930_7)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560930_8)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560930_9))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560930_10))
            (.leaf leaf_relativeHlawka320Band0BoxCap560930_11))
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560930_12)
            (.leaf leaf_relativeHlawka320Band0BoxCap560930_13)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560930_14))
      (.leaf leaf_relativeHlawka320Band0BoxCap560930_15))
    (.split 2 false
      (.split 1 false
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560930_16)
          (.leaf leaf_relativeHlawka320Band0BoxCap560930_17))
        (.leaf leaf_relativeHlawka320Band0BoxCap560930_18))
      (.leaf leaf_relativeHlawka320Band0BoxCap560930_19))

private def supportIndex_relativeHlawka320Band0BoxCap560930 {n : ℕ} (start : ℕ) (h : start+n≤98)
    (j : Fin n) : Fin 98 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560930_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560930.support (supportIndex_relativeHlawka320Band0BoxCap560930 0 (by decide) j)).witness).Valid supportGridRelative2067d640n128 (2067/1427:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560930_through98 : ∀ j : Fin 34, ((model_relativeHlawka320Band0BoxCap560930.support (supportIndex_relativeHlawka320Band0BoxCap560930 64 (by decide) j)).witness).Valid supportGridRelative2067d640n128 (2067/1427:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560930 : ∀ j, ((model_relativeHlawka320Band0BoxCap560930.support j).witness).Valid supportGridRelative2067d640n128 (2067/1427:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560930 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560930_through64 a
    rwa [hEq] at hValid
  by_cases ht98 : j.val<98
  · let a : Fin 34 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560930 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560930_through98 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560930_0_valid : leaf_relativeHlawka320Band0BoxCap560930_0.Valid model_relativeHlawka320Band0BoxCap560930 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560930_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_1_valid : leaf_relativeHlawka320Band0BoxCap560930_1.Valid model_relativeHlawka320Band0BoxCap560930 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560930_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_2_valid : leaf_relativeHlawka320Band0BoxCap560930_2.Valid model_relativeHlawka320Band0BoxCap560930 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560930_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_3_valid : leaf_relativeHlawka320Band0BoxCap560930_3.Valid model_relativeHlawka320Band0BoxCap560930 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560930_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_4_valid : leaf_relativeHlawka320Band0BoxCap560930_4.Valid model_relativeHlawka320Band0BoxCap560930 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560930_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_5_valid : leaf_relativeHlawka320Band0BoxCap560930_5.Valid model_relativeHlawka320Band0BoxCap560930 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560930_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_6_valid : leaf_relativeHlawka320Band0BoxCap560930_6.Valid model_relativeHlawka320Band0BoxCap560930 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560930_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_7_valid : leaf_relativeHlawka320Band0BoxCap560930_7.Valid model_relativeHlawka320Band0BoxCap560930 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560930_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_8_valid : leaf_relativeHlawka320Band0BoxCap560930_8.Valid model_relativeHlawka320Band0BoxCap560930 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560930_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_9_valid : leaf_relativeHlawka320Band0BoxCap560930_9.Valid model_relativeHlawka320Band0BoxCap560930 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560930_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_10_valid : leaf_relativeHlawka320Band0BoxCap560930_10.Valid model_relativeHlawka320Band0BoxCap560930 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560930_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_11_valid : leaf_relativeHlawka320Band0BoxCap560930_11.Valid model_relativeHlawka320Band0BoxCap560930 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560930_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_12_valid : leaf_relativeHlawka320Band0BoxCap560930_12.Valid model_relativeHlawka320Band0BoxCap560930 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560930_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_13_valid : leaf_relativeHlawka320Band0BoxCap560930_13.Valid model_relativeHlawka320Band0BoxCap560930 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560930_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_14_valid : leaf_relativeHlawka320Band0BoxCap560930_14.Valid model_relativeHlawka320Band0BoxCap560930 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560930_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_15_valid : leaf_relativeHlawka320Band0BoxCap560930_15.Valid model_relativeHlawka320Band0BoxCap560930 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560930_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_16_valid : leaf_relativeHlawka320Band0BoxCap560930_16.Valid model_relativeHlawka320Band0BoxCap560930 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560930_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_17_valid : leaf_relativeHlawka320Band0BoxCap560930_17.Valid model_relativeHlawka320Band0BoxCap560930 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560930_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_18_valid : leaf_relativeHlawka320Band0BoxCap560930_18.Valid model_relativeHlawka320Band0BoxCap560930 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560930_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560930_19_valid : leaf_relativeHlawka320Band0BoxCap560930_19.Valid model_relativeHlawka320Band0BoxCap560930 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560930) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560930_19 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560930 : tree_relativeHlawka320Band0BoxCap560930.Valid model_relativeHlawka320Band0BoxCap560930 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560930_0_valid,leaf_relativeHlawka320Band0BoxCap560930_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560930_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560930_3_valid,leaf_relativeHlawka320Band0BoxCap560930_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560930_5_valid,leaf_relativeHlawka320Band0BoxCap560930_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560930_7_valid,⟨leaf_relativeHlawka320Band0BoxCap560930_8_valid,leaf_relativeHlawka320Band0BoxCap560930_9_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560930_10_valid⟩,leaf_relativeHlawka320Band0BoxCap560930_11_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560930_12_valid,leaf_relativeHlawka320Band0BoxCap560930_13_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560930_14_valid⟩,leaf_relativeHlawka320Band0BoxCap560930_15_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560930_16_valid,leaf_relativeHlawka320Band0BoxCap560930_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560930_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560930_19_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560930 (p : ℝ) (hpa : (1033/320 : ℝ)≤p) (hpb : p≤(2067/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (60576233/51650000 : ℝ) (147685887/64562500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560930.orders model_relativeHlawka320Band0BoxCap560930.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560930,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560930.orders model_relativeHlawka320Band0BoxCap560930.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560930.orders model_relativeHlawka320Band0BoxCap560930.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560930.caps j).Valid (1033/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560930_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_11_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560930.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560930.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560930,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560930.signs i (model_relativeHlawka320Band0BoxCap560930.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560930 p (1033/320 : ℝ) (2067/640:ℚ) (2067/1427:ℚ) supportGridRelative2067d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2067d640n128,support_relativeHlawka320Band0BoxCap560930,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560930 valid_relativeHlawka320Band0BoxCap560930
private def model_relativeHlawka320Band0BoxCap560931 : ChartReplay 128 185 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2067d640n128 (by decide) (2067/1427:ℚ) 6414626693424956745369008578548101232794800691434663275262003666090232337228653727072486398382069239407558523461789810639080283621108559813274839509214287104516290006333037989031902518694568369858283345565249240547131061878908545391190288102708581465389475095799912176765988791103113495897328683864657243776517254570484445002633684242759589654311221807590657011974411123142109756905174755001552145371551450287303908731355391899228661877719144127156864798698501812629097027843713995463349998030833301361698487248302614508051373832846491400804662245209517835534888484704662438409939122721441649157651768571768580857284044512787944425827096676465083580388782357116298238514738195951157561521862866294923358277955269956861166903112453695848962944501403975273697057328149974711156791438438485127939334071411763575487972163150797484926464751578688528556733565344770636874271052277404426220210194981327941416892545805241528053279617577646957041021113613433076758759725376473764831280010910087509481711063879867306306026569985419573820133557361782735203192915855465183830436384030691580750600867107631967041315442410363765245569148643134559737398514234215901757384947843829489891931402561431932624058758022733234451458128466146711466686498422729539403006155253932583412402820378566373901121300205589564744394329230370311624960283665973071092050527521485485148575121069897539463900496502406611287371260586620621551444202897647796474509819643597586464524561654324713992280901110195137482863350329968467747078022725264232364762669351409895385812565501380335701362429937406813373716044399260508736994285341027193486340404394339091985653882402110894241604861120161582467076024031916247710555757602661963163619999894821416198200157185034572394975838895839778780584535735511438797761227016127230558412553669063561827734181720272933536535968068514690837128533209826204191667009830533462979309037963080174291713853167689505976375901639941614872587486234751099982077141309740436060669779877286126752530935606936853744189123442623830812017280715473037077855166756881442354577811939037824854005843913472483095653640139656271739786223356704784371094796129751224651812326765119076567707047483185057050869063212634988820321950931584515585598002221588303638651904319023397581964842387327316191571467358114331940974779311142644345171282068239344957468960813173224413937705999474463274647330605139646246027974050904793615907726185645899407472291186982622175477586150406194529724099900568935956914862737154414871122586579810259431583502951685720463649335176018366167877138093948431577740736259039028841626266556062202612318195961701278160652612808964114445751522931089488339265311793199085308742452068829296555797246153298394100031190232085195388129280323950171514398833829426798336127683062948107651827732920758699109738593199422380124600706313844629686326706476341969901099741562118154168393692075301447575998256709902888468022703113434443845635263500841157778816249105809954521643028557132388263129645155820276242732296993254891447903438645689269746394762676618989667610530949738802257818164372405690769059979300439963719501904048749849168520606976323332029299907616191995525240953740023746792534397014005128209594559017477241420207956962923801504682645443931065743080110189945373800104109543532689357503363389028310877240241710178224459834958427298840540316166381486692207789228464118626590535538258446560287440498439874601175890610946642946855782421114574166259213725520898510710804914848398088598820414077845249068517306621100578883420785235887002162819387388845875410280164427636694898350412393086154156828276547047613921582154089806863250026897475557910607627896881881946648857743606728788866530219120669313414274265353498317997935729841368425339602415885828873326540597640655988531736045530931290980432912542748222706362208519019103376863161610638876892667054759472801332589914746170404391808952635544359374940517771078703667385262360917144121672689192049644566528237500575608583219081864967944010895156239154702964995355918604157941265989857671956619699768746566854328518074876638454458961212291829174206348744017501968733979247438880018599272436654908480068430742160644882576131292266634118656634057575112080160743808326368217760030208154814991389144533881092798294144787822388474056022134965923687042214541561570796798740882280268131507364524257091991239382571254587076016213710264479741099675281679518735375837736638500600597576288650510304888643546900136651036375258058947424922457284906647649063065582327042554318746566849192188777812498366228098470334358977476889443794663652234656580753822922990304018132409468456695285101192205926719658721164469876298406392282251277170608995691012114114116683986654329387979019377077484860789804754562571060044944845063221665167287385088391913020290137141299047136 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560930_0,cap_relativeHlawka320Band0BoxCap560930_1,cap_relativeHlawka320Band0BoxCap560930_2,cap_relativeHlawka320Band0BoxCap560930_3,cap_relativeHlawka320Band0BoxCap560930_4,cap_relativeHlawka320Band0BoxCap560930_5,cap_relativeHlawka320Band0BoxCap560930_6,cap_relativeHlawka320Band0BoxCap560930_8,cap_relativeHlawka320Band0BoxCap560930_9,cap_relativeHlawka320Band0BoxCap560930_11,cap_relativeHlawka320Band0BoxCap560930_10,cap_relativeHlawka320Band0BoxCap560930_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560931_0 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504815804185236752569457004246503127629999312396260865623659065804363225886669709082469030826393167372681501885939449547050975348516772505615216235058012657281760246839984237586901623964076188515983615088230107664922659078720302595385644094926977 (-41699439581966523849/10330000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_1 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504703125160093152509329056719659981236157322396369344443434800513779634066351337947108937458022924273302430969853739319213435577447927789043813047912558202874540825149145778856404097964111395829131739716729074737539784231995411236649486513139841 (-416980990060131231230331/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_2 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504897669690558472608365732988298103172699715126983384852255461077578230875567578354249368882478029252515008255387752732896535548073738860643992276590264763437837746519255358849631640786802788924454187145001676849999251078212932393796628627808385 (-417004138331388376209669/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_3 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504899701351206151283011972887626897278172061745893739017181107170112196103662429856093408988705236942685333973710278525768929777744357102255272130156795992708517249308771377823209144244786497563855463721912574538227339816205625393548943181656322 (-26062773695255348192253/6456250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_4 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504733339600492128062940919541863059999964193935269729403331447041500964786656277469942864076375125093542003814923787021644128959264861508880434262358763811292349266361377572955632204311630155726414955701271701982802280760676075059411301455270019 (-416984591263277693859669/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_5 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504923898950456926978628966796322768637438070659058169173209988814554191937148669632226243479292548965742795579897554386393802675270052832478301691221627578356175840409999328273017279574961102217185897074312907526134673062328221299989991055077636 (-83401452665555011190811/20660000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_6 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504781760845924466534495800658537857390236023450690872350958138916626947645405590957668906760040022738918393838055861213859721366990303395485228330638903207368517300114706141203487396384500134739585279911002079437001151787311855966650203640074371 (-416990349407561083196379/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_7 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504741309961493765117908574634059542274252891917243748158990287944557805396100492478865134165428271947608262403376125061598959170657587987706081894033992873652450044016972988543980326165902218788644492635351378747222072350843400816722396814160132 (-83397106737520672044153/20660000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_8 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504797597380202795996792688557703840023202483285039189005533007174313186862141164662903109358441692412861891423147193259592785341065994967645203410827591718837855288595478029115732254020648796928494924982529900432549105883502493773795443674099972 (-83398446100399479512811/20660000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_9 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504674030737743255768259466847638583742161764964276310566507796926904930252797476687640347899478999366034406803156486626394750193344100750220868826928535133288884434910978553100792354820570766655822124657252452944407662160633875509910751804940419 (-41697752621383341292671/10330000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_10 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504866882217669119769408633958624413189817853501295152523319131477799032681960460969894332102927682749041647559845408604588231173001958734965419835613888293273579714042339215302357806251758830591436567424923179087936066448453009209554200713609347 (-4170004739585247081/1033000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_11 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504781292001159753360449033056500309794913527797239721370596574333586048117900154102430245399959368837131883598462990208797851768918876104934180120009260648197577073758743763075503839533796191352951102479123359613456222824796482564385555316220035 (-41699029166881223824671/10330000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_12 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504837188715897950632622584582311453753453771454630666792738311879706850473643563316646917922667093569673501742044932281418193265004415728385108615003981952807072382923649783742818083632623107625046671947921127036695846127876161722380687666229508 (-208498474334727606662193/51650000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_13 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504958827885435172613483474992638614211896956336888794436245642285128932232872848991080613891670599527850069217180078550209828827463006934307366633882723717238289718341643726039423017926112768470163506487480122687153826194213266822479858592297220 (-52126427054312439868887/12912500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_14 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504892746820528595830599618126016265054527279957616528839821132415045317359707558457850131263733970943034286004419602014750493381240517169894323245339120999601348405231096730353923591053852018897743464431660562008862476665858781878039697564283140 (-104250887113153879712193/25825000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_15 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3500066589046211584154816761812057334599462915191188561053907763939480196038901712345181184370362544262402729757173319893270570200189955249133301881485354220293910068963745695332866290038314025404955123017562354245274134264809363418186100711534849 (-416429342624969970273879/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_16 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504174841297875955719832972137804932561437211875103718701676998214732305732643448198368454517100114334055932911853932359184444596349613115520561632629540844054530751066601035726252238405505109264215641998286430639953194655527715415819153021776129 (-41691813234011161871421/10330000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_17 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3499636033270526449340722607449734452382921537194438461754169079608897461112047153266696693047163286813386301404123476142511941577213648216735627170566577071167964687291432531852999888019330185589401491493545913894367450759405773575062209185624321 (-20818905876022756428579/5165000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_18 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504354539077455371160481836486019207606244383149812905917105549800203988419595882303994986745369043018311182163209485063292400877959211362403688200096912743805025908137736454142371826378830424256532286020697740482625536970002395081806829094207616 (-416939508463559119809669/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_19 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3503134240342375834086918951020421336121997273776903348584577171947339122288887329019530160247415290339332866819674443993065470204185819742438936514562367673979402621609899454949876436045735162974859527145597422153402955546827024632359076014383232 (-416794326535577640399669/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_20 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3501561917329716574243430723033278131553770190419040470187800829356540915979284628236564294723082505082075674917896005481230693940590011108629961953857266022889904501968990230155350216032407573479327350688551601833937911132071629910219576925663494 (-416607268111881555676689/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_21 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504372537507037909888068891784597822541687613856081866625845293906660430786069721373737939264668695628931873097295265740972956807744053777823737734066803696019829172162482480054636991110717671768862197356566519893722069957782627263062859627016449 (-416941661225830027700331/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_22 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504096778644534656638676290747357209529524537374478626425685655850426970511312674987424873176408794296228825239028258993286005089214244911821037422433532887820611960009301065228686338025103815486642279663000124968971466216537110656987605350396166 (-52113607455663979751253/12912500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_23 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3503941070088754430556970916656137648065180402831390755566251996811021076198415410744608670364546909281341567892401604731704242409457701893389697074727346114559615827021493961257939524766788386712840366720988618552632603038315842208377072833179911 (-416890321934137985938269/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_24 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3504318568265221877176498090761365884358265582288260540711096354072064159515900627251936751707957374346481571005706764787580793889747988116245319020079968903269776610173713046481093217208441885429732061528829539924104302652058034872719594897625218 (-208467626503827003522093/51650000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_25 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3502906485974403044670983377886608856179112731002924728999983591382507901836221137704939372464626495317428439418219313047127701727728865386088936449292812699013112453308139007346830477449984667757464033482780832140031939828272007923286390294536322 (-83353447931618824573509/20660000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_26 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3501398577023042718679868240166465736955516790953085172779450747196088753623573236477769043332133636457114374275666469621431463026936700463162744322755537600340685715954471972286104137815646596527404512544484327621608642810985145992421707061723266 (-208293913301062240607907/51650000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560931_27 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3499025362964358893862808175831649793306346061863287178921430204519589521143459302619015382617482184488685571253157612638319608132517022487361331709050122580016149512071689046969215807151697070273186595402538058133315983429190667727444549276946562 (-83261092576417625452491/20660000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560931 : ChartTree 185 12 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560931_0)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560931_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560931_2)))
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560931_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560931_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560931_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560931_6)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560931_7)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560931_8)))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560931_9)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560931_10)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560931_11)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560931_12)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560931_13)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560931_14)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560931_15))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560931_16)
              (.leaf leaf_relativeHlawka320Band0BoxCap560931_17)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560931_18)
              (.leaf leaf_relativeHlawka320Band0BoxCap560931_19))
            (.leaf leaf_relativeHlawka320Band0BoxCap560931_20)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560931_21)
          (.leaf leaf_relativeHlawka320Band0BoxCap560931_22)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560931_23))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560931_24)
          (.leaf leaf_relativeHlawka320Band0BoxCap560931_25))
        (.leaf leaf_relativeHlawka320Band0BoxCap560931_26))
      (.leaf leaf_relativeHlawka320Band0BoxCap560931_27))

private def supportIndex_relativeHlawka320Band0BoxCap560931 {n : ℕ} (start : ℕ) (h : start+n≤185)
    (j : Fin n) : Fin 185 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560931_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560931.support (supportIndex_relativeHlawka320Band0BoxCap560931 0 (by decide) j)).witness).Valid supportGridRelative2067d640n128 (2067/1427:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560931_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560931.support (supportIndex_relativeHlawka320Band0BoxCap560931 64 (by decide) j)).witness).Valid supportGridRelative2067d640n128 (2067/1427:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560931_through185 : ∀ j : Fin 57, ((model_relativeHlawka320Band0BoxCap560931.support (supportIndex_relativeHlawka320Band0BoxCap560931 128 (by decide) j)).witness).Valid supportGridRelative2067d640n128 (2067/1427:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560931 : ∀ j, ((model_relativeHlawka320Band0BoxCap560931.support j).witness).Valid supportGridRelative2067d640n128 (2067/1427:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560931 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560931_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560931 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560931_through128 a
    rwa [hEq] at hValid
  by_cases ht185 : j.val<185
  · let a : Fin 57 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560931 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560931_through185 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560931_0_valid : leaf_relativeHlawka320Band0BoxCap560931_0.Valid model_relativeHlawka320Band0BoxCap560931 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560931_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_1_valid : leaf_relativeHlawka320Band0BoxCap560931_1.Valid model_relativeHlawka320Band0BoxCap560931 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560931_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_2_valid : leaf_relativeHlawka320Band0BoxCap560931_2.Valid model_relativeHlawka320Band0BoxCap560931 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560931_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_3_valid : leaf_relativeHlawka320Band0BoxCap560931_3.Valid model_relativeHlawka320Band0BoxCap560931 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560931_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_4_valid : leaf_relativeHlawka320Band0BoxCap560931_4.Valid model_relativeHlawka320Band0BoxCap560931 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560931_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_5_valid : leaf_relativeHlawka320Band0BoxCap560931_5.Valid model_relativeHlawka320Band0BoxCap560931 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560931_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_6_valid : leaf_relativeHlawka320Band0BoxCap560931_6.Valid model_relativeHlawka320Band0BoxCap560931 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560931_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_7_valid : leaf_relativeHlawka320Band0BoxCap560931_7.Valid model_relativeHlawka320Band0BoxCap560931 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560931_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_8_valid : leaf_relativeHlawka320Band0BoxCap560931_8.Valid model_relativeHlawka320Band0BoxCap560931 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560931_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_9_valid : leaf_relativeHlawka320Band0BoxCap560931_9.Valid model_relativeHlawka320Band0BoxCap560931 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560931_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_10_valid : leaf_relativeHlawka320Band0BoxCap560931_10.Valid model_relativeHlawka320Band0BoxCap560931 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560931_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_11_valid : leaf_relativeHlawka320Band0BoxCap560931_11.Valid model_relativeHlawka320Band0BoxCap560931 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560931_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_12_valid : leaf_relativeHlawka320Band0BoxCap560931_12.Valid model_relativeHlawka320Band0BoxCap560931 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560931_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_13_valid : leaf_relativeHlawka320Band0BoxCap560931_13.Valid model_relativeHlawka320Band0BoxCap560931 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560931_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_14_valid : leaf_relativeHlawka320Band0BoxCap560931_14.Valid model_relativeHlawka320Band0BoxCap560931 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560931_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_15_valid : leaf_relativeHlawka320Band0BoxCap560931_15.Valid model_relativeHlawka320Band0BoxCap560931 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560931_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_16_valid : leaf_relativeHlawka320Band0BoxCap560931_16.Valid model_relativeHlawka320Band0BoxCap560931 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560931_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_17_valid : leaf_relativeHlawka320Band0BoxCap560931_17.Valid model_relativeHlawka320Band0BoxCap560931 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560931_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_18_valid : leaf_relativeHlawka320Band0BoxCap560931_18.Valid model_relativeHlawka320Band0BoxCap560931 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560931_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_19_valid : leaf_relativeHlawka320Band0BoxCap560931_19.Valid model_relativeHlawka320Band0BoxCap560931 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560931_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_20_valid : leaf_relativeHlawka320Band0BoxCap560931_20.Valid model_relativeHlawka320Band0BoxCap560931 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560931_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_21_valid : leaf_relativeHlawka320Band0BoxCap560931_21.Valid model_relativeHlawka320Band0BoxCap560931 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560931_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_22_valid : leaf_relativeHlawka320Band0BoxCap560931_22.Valid model_relativeHlawka320Band0BoxCap560931 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560931_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_23_valid : leaf_relativeHlawka320Band0BoxCap560931_23.Valid model_relativeHlawka320Band0BoxCap560931 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560931_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_24_valid : leaf_relativeHlawka320Band0BoxCap560931_24.Valid model_relativeHlawka320Band0BoxCap560931 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560931_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_25_valid : leaf_relativeHlawka320Band0BoxCap560931_25.Valid model_relativeHlawka320Band0BoxCap560931 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560931_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_26_valid : leaf_relativeHlawka320Band0BoxCap560931_26.Valid model_relativeHlawka320Band0BoxCap560931 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560931_26 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560931_27_valid : leaf_relativeHlawka320Band0BoxCap560931_27.Valid model_relativeHlawka320Band0BoxCap560931 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560931) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560931_27 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560931 : tree_relativeHlawka320Band0BoxCap560931.Valid model_relativeHlawka320Band0BoxCap560931 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560931_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560931_1_valid,leaf_relativeHlawka320Band0BoxCap560931_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560931_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560931_4_valid,leaf_relativeHlawka320Band0BoxCap560931_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560931_6_valid,⟨leaf_relativeHlawka320Band0BoxCap560931_7_valid,leaf_relativeHlawka320Band0BoxCap560931_8_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560931_9_valid,⟨leaf_relativeHlawka320Band0BoxCap560931_10_valid,leaf_relativeHlawka320Band0BoxCap560931_11_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560931_12_valid,⟨leaf_relativeHlawka320Band0BoxCap560931_13_valid,leaf_relativeHlawka320Band0BoxCap560931_14_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560931_15_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560931_16_valid,leaf_relativeHlawka320Band0BoxCap560931_17_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560931_18_valid,leaf_relativeHlawka320Band0BoxCap560931_19_valid⟩,leaf_relativeHlawka320Band0BoxCap560931_20_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560931_21_valid,leaf_relativeHlawka320Band0BoxCap560931_22_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560931_23_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560931_24_valid,leaf_relativeHlawka320Band0BoxCap560931_25_valid⟩,leaf_relativeHlawka320Band0BoxCap560931_26_valid⟩,leaf_relativeHlawka320Band0BoxCap560931_27_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560931 (p : ℝ) (hpa : (1033/320 : ℝ)≤p) (hpb : p≤(2067/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (60576233/51650000 : ℝ) (147685887/64562500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560931.orders model_relativeHlawka320Band0BoxCap560931.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560931,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560931.orders model_relativeHlawka320Band0BoxCap560931.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560931.orders model_relativeHlawka320Band0BoxCap560931.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560931.caps j).Valid (1033/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560930_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560930_7_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560931.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560931.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560931,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560931.signs i (model_relativeHlawka320Band0BoxCap560931.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560931 p (1033/320 : ℝ) (2067/640:ℚ) (2067/1427:ℚ) supportGridRelative2067d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2067d640n128,support_relativeHlawka320Band0BoxCap560931,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560931 valid_relativeHlawka320Band0BoxCap560931
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1033/320 : ℝ)≤p) (hb : p≤(2067/640 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (60576233/51650000 : ℝ) (147685887/64562500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560930 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560931 p ha hb X h he ht

#print axioms solution
