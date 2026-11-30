-- Prove2me | solution 1 for Hlawka320.b0r134s0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T10:31:44.928524+00:00
-- url     : https://prove2.me/submissions/b82f493d-dc3a-46ed-bce8-49880e68352b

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
private def cap_relativeHlawka320b0r134Branch00_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16071/25000000:ℚ),(18817/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r134Branch00_0_valid : cap_relativeHlawka320b0r134Branch00_0.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r134Branch00_0) (p:=(1033/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(1297030477/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1297030477/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r134Branch00_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18817/6250000:ℚ),(18817/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r134Branch00_1_valid : cap_relativeHlawka320b0r134Branch00_1.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r134Branch00_1) (p:=(1033/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r134Branch00_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999704014859/1000000000000:ℚ),(26893/5000000:ℚ),(60209/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r134Branch00_2_valid : cap_relativeHlawka320b0r134Branch00_2.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r134Branch00_2) (p:=(1033/320:ℚ)) (caps:=![⟨(1297030477/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1297030477/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r134Branch00_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(999704014859/1000000000000:ℚ),(26893/5000000:ℚ),(32139/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r134Branch00_3_valid : cap_relativeHlawka320b0r134Branch00_3.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r134Branch00_3) (p:=(1033/320:ℚ)) (caps:=![⟨(1297030477/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1297030477/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r134Branch00_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4997040429797/5000000000000:ℚ),(134453/25000000:ℚ),(134453/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r134Branch00_4_valid : cap_relativeHlawka320b0r134Branch00_4.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r134Branch00_4) (p:=(1033/320:ℚ)) (caps:=![⟨(1297030477/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩,⟨(1297030477/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0r134Branch00 : ChartReplay 128 32 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2067d640n128 (by decide) (2067/1427:ℚ) 1534939902083955638276956738686566132492000711953321046208680663902093702655455257915673215056739633443798876635590475068673380863649813546092420769640524499583839331285218705169435744892954235895273771772229070984550443504465123631504620354138024493496586160409373131884071343806450824982470161016724568864770331329823731689296291533546471380978092327270451430153489313989553108991440616509065134506733682763617004317759391469896730227973251473811079936972321100222138071681568638602441476604631377239065185299247608777446317487607950411103151257148210492649378707664925986158799248341957175295791744826513198856473361252738031464383505595641839615191109289524921662271420898529210114132308654017805076050201732956098374533258955635125385446551239004281890366643369400554568448834375018395192369928312355579384821553192170000741 j.val
  caps := ![cap_relativeHlawka320b0r134Branch00_0,cap_relativeHlawka320b0r134Branch00_1,cap_relativeHlawka320b0r134Branch00_2,cap_relativeHlawka320b0r134Branch00_3,cap_relativeHlawka320b0r134Branch00_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r134Branch00_0 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3504983129672411662546483592355580913426302553694625926500781861811059300553961749624397508296877063182528029772303292018930790242827589726925525968328595654582968562128065269496718243041302300460730187766440876456016570121108959502936863230914689 (-417014306707586840769669/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch00_1 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3504925409672477215198424508806236865903687339841645971562466612418922509312756980945540557572695304431405090782055235321038095801029091570348535343722996735299347853466039903962181170503381413664757507796892748710003117809905208575272134121009410 (-20850372156675983583/5165000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch00_2 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3504823357795336483643200715848573628769426636531325393816988701600838656292615889473625866294344167837421256508388708643529079223031418508788153169811322321425798653553570858286768428888817136510406509738538256968491680342910117737908856228601987 (-416995296848166325640331/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch00_3 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3504743055105896578354467915837649058012357898537410504667221555202598227707438212307269714681247074790191301367234781309496535547461229495596498531249076706871679176791655707399524455956112629398107546006297880259082175247825734611568278971527428 (-416985741323544245199669/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch00_4 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3504798170412692870762077006904360450523842489545064208893068683989189244967361015968140184112946357002073192930214024339444866642651171024585754975370959110931299006523347827304262009185143122757763239967331515870142574504496670863668444189339908 (-83398461752365676516811/20660000000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r134Branch00 : ChartTree 32 5 :=
  .split 0 false
    (.leaf leaf_relativeHlawka320b0r134Branch00_0)
    (.split 1 false
      (.leaf leaf_relativeHlawka320b0r134Branch00_1)
      (.split 0 true
        (.leaf leaf_relativeHlawka320b0r134Branch00_2)
        (.split 1 true
          (.leaf leaf_relativeHlawka320b0r134Branch00_3)
          (.leaf leaf_relativeHlawka320b0r134Branch00_4))))

private theorem support_relativeHlawka320b0r134Branch00 : ∀ j, ((model_relativeHlawka320b0r134Branch00.support j).witness).Valid supportGridRelative2067d640n128 (2067/1427:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r134Branch00_0_valid : leaf_relativeHlawka320b0r134Branch00_0.Valid model_relativeHlawka320b0r134Branch00 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch00) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320b0r134Branch00_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch00_1_valid : leaf_relativeHlawka320b0r134Branch00_1.Valid model_relativeHlawka320b0r134Branch00 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch00) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka320b0r134Branch00_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch00_2_valid : leaf_relativeHlawka320b0r134Branch00_2.Valid model_relativeHlawka320b0r134Branch00 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch00) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320b0r134Branch00_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch00_3_valid : leaf_relativeHlawka320b0r134Branch00_3.Valid model_relativeHlawka320b0r134Branch00 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch00) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320b0r134Branch00_3 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch00_4_valid : leaf_relativeHlawka320b0r134Branch00_4.Valid model_relativeHlawka320b0r134Branch00 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch00) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320b0r134Branch00_4 (by decide +kernel)

private theorem valid_relativeHlawka320b0r134Branch00 : tree_relativeHlawka320b0r134Branch00.Valid model_relativeHlawka320b0r134Branch00 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false) := by
  exact ⟨leaf_relativeHlawka320b0r134Branch00_0_valid,⟨leaf_relativeHlawka320b0r134Branch00_1_valid,⟨leaf_relativeHlawka320b0r134Branch00_2_valid,⟨leaf_relativeHlawka320b0r134Branch00_3_valid,leaf_relativeHlawka320b0r134Branch00_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320b0r134Branch00 (p : ℝ) (hpa : (1033/320 : ℝ)≤p) (hpb : p≤(2067/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (60576233/51650000 : ℝ) (147685887/64562500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r134Branch00.orders model_relativeHlawka320b0r134Branch00.signs := by
    simpa only [model_relativeHlawka320b0r134Branch00,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r134Branch00.orders model_relativeHlawka320b0r134Branch00.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r134Branch00.orders model_relativeHlawka320b0r134Branch00.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r134Branch00.caps j).Valid (1033/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r134Branch00_0_valid
    · exact cap_relativeHlawka320b0r134Branch00_1_valid
    · exact cap_relativeHlawka320b0r134Branch00_2_valid
    · exact cap_relativeHlawka320b0r134Branch00_3_valid
    · exact cap_relativeHlawka320b0r134Branch00_4_valid
  have hExtra : model_relativeHlawka320b0r134Branch00.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r134Branch00.extra.bound := by
    simp only [model_relativeHlawka320b0r134Branch00,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r134Branch00.signs i (model_relativeHlawka320b0r134Branch00.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r134Branch00 p (1033/320 : ℝ) (2067/640:ℚ) (2067/1427:ℚ) supportGridRelative2067d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2067d640n128,support_relativeHlawka320b0r134Branch00,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r134Branch00] using hRegion) tree_relativeHlawka320b0r134Branch00 valid_relativeHlawka320b0r134Branch00
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def model_relativeHlawka320b0r134Branch10 : ChartReplay 128 30 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2067d640n128 (by decide) (2067/1427:ℚ) 253267338707926353480893020468597079839592043116179152386111227877848580331392742725250933550912464316357813047705349648257146042511484264308162785854619716344790025602143299401233030876373756094247969119074163732780878719621729855142393174976447334134421304840780075634984551909568593518486061257576164368094498839301671175366520266064616980318584117591847111680162145165643335256958717179354702217739173957270294069114359982138031775908228115505628264078611364739050319681081999367383117150024450933918608662785641468940936900548059082930180322382825083215454358864597473225656430683355780691400267838677416549811311829779315687636210597199882031747272911635521242494502371041356734595311629532290384996069522937244405111331916139264922949340430944853816624154193878817671021 j.val
  caps := ![cap_relativeHlawka320b0r134Branch00_0,cap_relativeHlawka320b0r134Branch00_2,cap_relativeHlawka320b0r134Branch00_3,cap_relativeHlawka320b0r134Branch00_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r134Branch10_0 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 3504828541134680387138998327102048368649528049872163043906054534858878912141880087573631559110871581877454447594297209494749762813608122087257893035047434944766646535135413929161934820513353796691573719884658382596785917321211638230603425642844289 (-416995915087206912517041/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch10_1 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 3504829296495690769899777801810390274984193279102089487109467930095449700540408725892642737029351696225840960010842697589748429497452826113771316443476449134119212837371072246458125242302879231765513644447568452758327447966484785956223178341294211 (-416995998400327093213089/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch10_2 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 3504738496892905511942629306937988751077676751102048700694031632392566890806167651410163686811266182140460663712551344269325242489640788492525140604611976268092734336062285701875723661226209546318586025767576942320288829318075906482041668511379715 (-83397038797189477548153/20660000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch10_3 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 3504796998300781521101273927118456965151657237884018830666937925276850424563794777171243005123812458699855297018049070453492496329680618189091090063528252580953861726385467248013144034681108102570266113572434586220454831477984401346436697869955331 (-208496079047022624812193/51650000000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r134Branch10 : ChartTree 30 4 :=
  .split 0 false
    (.leaf leaf_relativeHlawka320b0r134Branch10_0)
    (.split 0 true
      (.leaf leaf_relativeHlawka320b0r134Branch10_1)
      (.split 2 true
        (.leaf leaf_relativeHlawka320b0r134Branch10_2)
        (.leaf leaf_relativeHlawka320b0r134Branch10_3)))

private theorem support_relativeHlawka320b0r134Branch10 : ∀ j, ((model_relativeHlawka320b0r134Branch10.support j).witness).Valid supportGridRelative2067d640n128 (2067/1427:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r134Branch10_0_valid : leaf_relativeHlawka320b0r134Branch10_0.Valid model_relativeHlawka320b0r134Branch10 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch10) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320b0r134Branch10_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch10_1_valid : leaf_relativeHlawka320b0r134Branch10_1.Valid model_relativeHlawka320b0r134Branch10 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch10) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka320b0r134Branch10_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch10_2_valid : leaf_relativeHlawka320b0r134Branch10_2.Valid model_relativeHlawka320b0r134Branch10 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch10) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320b0r134Branch10_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch10_3_valid : leaf_relativeHlawka320b0r134Branch10_3.Valid model_relativeHlawka320b0r134Branch10 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch10) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320b0r134Branch10_3 (by decide +kernel)

private theorem valid_relativeHlawka320b0r134Branch10 : tree_relativeHlawka320b0r134Branch10.Valid model_relativeHlawka320b0r134Branch10 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) := by
  exact ⟨leaf_relativeHlawka320b0r134Branch10_0_valid,⟨leaf_relativeHlawka320b0r134Branch10_1_valid,⟨leaf_relativeHlawka320b0r134Branch10_2_valid,leaf_relativeHlawka320b0r134Branch10_3_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320b0r134Branch10 (p : ℝ) (hpa : (1033/320 : ℝ)≤p) (hpb : p≤(2067/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (60576233/51650000 : ℝ) (147685887/64562500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r134Branch10.orders model_relativeHlawka320b0r134Branch10.signs := by
    simpa only [model_relativeHlawka320b0r134Branch10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r134Branch10.orders model_relativeHlawka320b0r134Branch10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r134Branch10.orders model_relativeHlawka320b0r134Branch10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r134Branch10.caps j).Valid (1033/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r134Branch00_0_valid
    · exact cap_relativeHlawka320b0r134Branch00_2_valid
    · exact cap_relativeHlawka320b0r134Branch00_3_valid
    · exact cap_relativeHlawka320b0r134Branch00_4_valid
  have hExtra : model_relativeHlawka320b0r134Branch10.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r134Branch10.extra.bound := by
    simp only [model_relativeHlawka320b0r134Branch10,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r134Branch10.signs i (model_relativeHlawka320b0r134Branch10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r134Branch10 p (1033/320 : ℝ) (2067/640:ℚ) (2067/1427:ℚ) supportGridRelative2067d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2067d640n128,support_relativeHlawka320b0r134Branch10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r134Branch10] using hRegion) tree_relativeHlawka320b0r134Branch10 valid_relativeHlawka320b0r134Branch10
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def model_relativeHlawka320b0r134Branch20 : ChartReplay 128 30 3 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2067d640n128 (by decide) (2067/1427:ℚ) 253283177307227439281100206632845261723617354397832508937080382303534221269007437592966072992468079399183181832822193638714842434662824347369483842138434861625660738071034893544698890884181145490710688959636459590632291403513524768120969320445010450978099739931525680139572057110744171434228378454976755256928937812344837662462906722693458867175367684149694513930496169489457565995299351880150544701308824735043345359916607729478406522009014469647496633557159771045920099350521331297094715283036986098826178637192014205579882662247051697372125781442780600885007440247671001318371515730687088891058431940385924347863240922322179532275165047405962391820263842925513216588830888573682933610357916861254036542374481293001396785529689726417275793658821828537031350478651843888983000 j.val
  caps := ![cap_relativeHlawka320b0r134Branch00_0,cap_relativeHlawka320b0r134Branch00_3,cap_relativeHlawka320b0r134Branch00_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r134Branch20_0 : ReplayLeaf 30 3 := (decodeReplayLeaf 16 3504948825863786211794720789011577465191745738593679309087770424236826278262795325866197750202246974835512933032111818686188261843986139366211740651271498470900823230825891576153166038296986486463182783414869367643049017238214856785269594793455745 (-417010220642106405836379/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch20_1 : ReplayLeaf 30 3 := (decodeReplayLeaf 16 3504953331982914299267494371119491557515384567890147418066563362419652082503273729149936057201682955711995737433056499128169301719010159696756413112444309555756586991292481197503196517731422579937516738044028240844267107236582301353054430293991553 (-417010765295937953242959/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch20_2 : ReplayLeaf 30 3 := (decodeReplayLeaf 16 3504950935665227769828193701149384172967681087066905503604061455062246852064049614135301580500715816304411715481536232688360903202323062787704148130824227959796832140003127221327418371636833472557580132206806497888120688248478066590489197987385473 (-41701047730289211856329/10330000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch20_3 : ReplayLeaf 30 3 := (decodeReplayLeaf 16 3504945700232020266993285640220567105518068683451254758975512253234545433084589749371282133367776414844503713829988108438673232028953935695497847017468135408217318928589544325764298055848619088267633951699179926712751886511412131546357370930925697 (-83401970350981935548811/20660000000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r134Branch20 : ChartTree 30 3 :=
  .split 1 true
    (.split 2 true
      (.leaf leaf_relativeHlawka320b0r134Branch20_0)
      (.leaf leaf_relativeHlawka320b0r134Branch20_1))
    (.split 2 true
      (.leaf leaf_relativeHlawka320b0r134Branch20_2)
      (.leaf leaf_relativeHlawka320b0r134Branch20_3))

private theorem support_relativeHlawka320b0r134Branch20 : ∀ j, ((model_relativeHlawka320b0r134Branch20.support j).witness).Valid supportGridRelative2067d640n128 (2067/1427:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r134Branch20_0_valid : leaf_relativeHlawka320b0r134Branch20_0.Valid model_relativeHlawka320b0r134Branch20 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch20) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320b0r134Branch20_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch20_1_valid : leaf_relativeHlawka320b0r134Branch20_1.Valid model_relativeHlawka320b0r134Branch20 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch20) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320b0r134Branch20_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch20_2_valid : leaf_relativeHlawka320b0r134Branch20_2.Valid model_relativeHlawka320b0r134Branch20 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch20) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320b0r134Branch20_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch20_3_valid : leaf_relativeHlawka320b0r134Branch20_3.Valid model_relativeHlawka320b0r134Branch20 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch20) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320b0r134Branch20_3 (by decide +kernel)

private theorem valid_relativeHlawka320b0r134Branch20 : tree_relativeHlawka320b0r134Branch20.Valid model_relativeHlawka320b0r134Branch20 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) := by
  exact ⟨⟨leaf_relativeHlawka320b0r134Branch20_0_valid,leaf_relativeHlawka320b0r134Branch20_1_valid⟩,⟨leaf_relativeHlawka320b0r134Branch20_2_valid,leaf_relativeHlawka320b0r134Branch20_3_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320b0r134Branch20 (p : ℝ) (hpa : (1033/320 : ℝ)≤p) (hpb : p≤(2067/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (60576233/51650000 : ℝ) (147685887/64562500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r134Branch20.orders model_relativeHlawka320b0r134Branch20.signs := by
    simpa only [model_relativeHlawka320b0r134Branch20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r134Branch20.orders model_relativeHlawka320b0r134Branch20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r134Branch20.orders model_relativeHlawka320b0r134Branch20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r134Branch20.caps j).Valid (1033/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r134Branch00_0_valid
    · exact cap_relativeHlawka320b0r134Branch00_3_valid
    · exact cap_relativeHlawka320b0r134Branch00_4_valid
  have hExtra : model_relativeHlawka320b0r134Branch20.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r134Branch20.extra.bound := by
    simp only [model_relativeHlawka320b0r134Branch20,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r134Branch20.signs i (model_relativeHlawka320b0r134Branch20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r134Branch20 p (1033/320 : ℝ) (2067/640:ℚ) (2067/1427:ℚ) supportGridRelative2067d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2067d640n128,support_relativeHlawka320b0r134Branch20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r134Branch20] using hRegion) tree_relativeHlawka320b0r134Branch20 valid_relativeHlawka320b0r134Branch20
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def cap_relativeHlawka320b0r134Branch30_1 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(999704014859/1000000000000:ℚ),(26893/5000000:ℚ),(343/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r134Branch30_1_valid : cap_relativeHlawka320b0r134Branch30_1.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r134Branch30_1) (p:=(1033/320:ℚ)) (caps:=![⟨(1297030477/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1297030477/10000000000000:ℚ),(138416457/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(138416457/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r134Branch30_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(1999344838147/2000000000000:ℚ),(107571/20000000:ℚ),(28709/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r134Branch30_2_valid : cap_relativeHlawka320b0r134Branch30_2.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r134Branch30_2) (p:=(1033/320:ℚ)) (caps:=![⟨(1297030477/10000000000000:ℚ),(138416457/10000000000000:ℚ)⟩,⟨(1297030477/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(138416457/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r134Branch30_3 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(1249739366021/1250000000000:ℚ),(347337/100000000:ℚ),(28709/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r134Branch30_3_valid : cap_relativeHlawka320b0r134Branch30_3.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r134Branch30_3) (p:=(1033/320:ℚ)) (caps:=![⟨(1297030477/10000000000000:ℚ),(138416457/10000000000000:ℚ)⟩,⟨(1297030477/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩,⟨(4801697279/10000000000000:ℚ),(138416457/10000000000000:ℚ)⟩,⟨(4801697279/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r134Branch30_4 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2498585700833/2500000000000:ℚ),(728373/100000000:ℚ),(14351/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r134Branch30_4_valid : cap_relativeHlawka320b0r134Branch30_4.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r134Branch30_4) (p:=(1033/320:ℚ)) (caps:=![⟨(4801697279/10000000000000:ℚ),(138416457/10000000000000:ℚ)⟩,⟨(4801697279/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(138416457/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r134Branch30_5 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(624704468959/625000000000:ℚ),(134453/25000000:ℚ),(347309/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r134Branch30_5_valid : cap_relativeHlawka320b0r134Branch30_5.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r134Branch30_5) (p:=(1033/320:ℚ)) (caps:=![⟨(1297030477/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩,⟨(1297030477/10000000000000:ℚ),(4801697279/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(4801697279/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r134Branch30_6 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(999170038507/1000000000000:ℚ),(268841/50000000:ℚ),(145663/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r134Branch30_6_valid : cap_relativeHlawka320b0r134Branch30_6.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r134Branch30_6) (p:=(1033/320:ℚ)) (caps:=![⟨(1297030477/10000000000000:ℚ),(4801697279/10000000000000:ℚ)⟩,⟨(1297030477/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(4801697279/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r134Branch30_7 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4998231073541/5000000000000:ℚ),(347309/100000000:ℚ),(347309/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r134Branch30_7_valid : cap_relativeHlawka320b0r134Branch30_7.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r134Branch30_7) (p:=(1033/320:ℚ)) (caps:=![⟨(1297030477/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩,⟨(1297030477/10000000000000:ℚ),(4801697279/10000000000000:ℚ)⟩,⟨(4801697279/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩,⟨(4801697279/10000000000000:ℚ),(4801697279/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r134Branch30_8 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9992890741169/10000000000000:ℚ),(145663/20000000:ℚ),(13889/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r134Branch30_8_valid : cap_relativeHlawka320b0r134Branch30_8.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r134Branch30_8) (p:=(1033/320:ℚ)) (caps:=![⟨(4801697279/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩,⟨(4801697279/10000000000000:ℚ),(4801697279/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(1297030477/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(4801697279/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0r134Branch30 : ChartReplay 128 138 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2067d640n128 (by decide) (2067/1427:ℚ) 234482770546914394584204561756769636704625596997338546966282566043190231825114439742387448489470897460035381949440145256763332162414168910188780813407571449187813066809284880352195987309389760523985377918570148171519581031156161323933926038279121593429838725151678984303703127017430035953865814540752546426011807862593056150323824396716283347260820991054625944798350879487798089851944970637945817812351378683578988053486051563200006559917210888748826625980824088589581505785840055352674127744374000174608851584072184812143930326802646243933383548761192052055939841396276799443679346949511874445289644773764760838121780071750119786368491913979334288003728555788201938016355586493346722389005261929578669261931061545174174221384300538998947770767722723936276122830284772807975442910980742492431803843005333050090793262003868918488630653975559197182762316252748352107011594738427220208526591343042701538794583168911422405038319478379889561728038914443427205429295031997705529083499695125453498141671809894509141878383439623282082940978475721890889485018702756620339554670563671111414795630717670919142773996032816796717067160614201562919619410090771357079545313432758338473778360810743029249705785973400119457939254666017722217260055936463900117692496929373738195944252941814418198533258286217514848923012626690124800236049821045418579234993447053313139426401280076671451415001783563742398160424846717070617949666303357140256128488845614468129867029146507110104109710725703550881227385282739081191810657449848936671080445051550828681619457777476770532800121366405385159016824583597551277500984590038333461832171791455687439638518585329616985845813851417241559187729116877106974172653343448274577349724594630805443344535353499735699550007389121127891402990872050843427222830526573119447873942338508209461069974994170622480175746975339110954650835435371892811056861127385959338527125570887315005397434842469217712924644856321773084275021656180243135168526050293410665153240002507775607346321243837326920308411198998785078287543242997135875922410448442824769264726308545106229771070995153752672666076164813502422972862906677187834104143033005179753041866866762589102738463291126849548992624922592353716700479452451249646536102566462727695638100659837533339406684432960619346513240586528011745753696830401841486096585474406245059041314906742120606998060606418693931312619201249501194059251499398238139623889129357169636914590853305937784944690504540945930427298845874709712946455723072025754050516169205313660415277432482301470025636030461786021088511561514507917202249573515059638798704417637935906625067979394424262947284703694208737250282660086768126095447784183939381751991673492768242137668482090154893865424498600710410906344513117083285695532849190996640566799239057697219194880338874006600043615748414244613171157687859463052304150281519458936553414652772928772564620666513483048514073330548433248940025408049906970827551863141528011570303243610596278739501281682194210672563156986711392736322085202096290222398353078271638665005781947588380250764819252351157866056006066807585249942879822410631957684486635124916866249036699850217653334489482077714074673576607339590301453991339135993909681005865636236503612610605618938532553482642372508964713058879362670174949016908192080035524858947245479262375561796406486448099739040131434342403893942102928566063096473468832926887414287141396692444363326232126747152177953574130894078603305514045691275832066962697861605364811487515820465367973615931789690557353641104624051153003360552389564426911733221768243104556635137257223349 j.val
  caps := ![cap_relativeHlawka320b0r134Branch00_3,cap_relativeHlawka320b0r134Branch30_1,cap_relativeHlawka320b0r134Branch30_2,cap_relativeHlawka320b0r134Branch30_3,cap_relativeHlawka320b0r134Branch30_4,cap_relativeHlawka320b0r134Branch30_5,cap_relativeHlawka320b0r134Branch30_6,cap_relativeHlawka320b0r134Branch30_7,cap_relativeHlawka320b0r134Branch30_8,cap_relativeHlawka320b0r134Branch00_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r134Branch30_0 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3503569692941160462440038108378020768502176660746133468849141164640983460551262409588702057405034132418430913255964041554841206180692645332020426216806857886211545616521228962002132911629481385720673293603443063853182779715001826481815537619218688 (-20842306887766853316171/5165000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_1 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3503281874349429147716768784604650026080809855095561640413445117126694164511684605740081807886726665797685677461100983452476452678981448010689176157590685419816668455707385899899765377626063626886978136437898641899898115085129568760332676185882752 (-83362379396808090858027/20660000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_2 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3503589462562076452573562832053529274756167047226460317998670732946633447920304335670667589939626170386008104969378376983902756272374841575602345729582765793352320348583254193454472218795218099996977392938154728010995273720015782142867241487786115 (-83369698523305492247343/20660000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_3 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3504967475466652775405924609226700518342827895585465268006762929964382987011670205445681508878961329890509048479665805163124361726099177120786573640580477694651808285080783302952615169481674397232895793097137317535723121813217008155407655099285635 (-41701244535975420176343/10330000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_4 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3504746493300838731881319576639046987460518531913225846616634490106042501353470240093498892229450926855355434465028980433859354970307735138543103172929295189274008103598690496183472647275572414042777368381768793567371459417207702240315745850785920 (-208493076345698149630269/51650000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_5 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3503679298428400890518566122724817295257750828713593460006477442425874984145599087737255096519406148169954916119065087990300913269308242195252824624357701998784882984541964381391108167504539060266629260787942985850591792044588328049134446535532675 (-20842959083386726977/5165000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_6 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3503520542381649176601793092254545910934740694244111621106900887901178239052395361853246772764434061639916848537398724471541628016249988893227301150420100101133717582082312862582705569111880811059245795323514798418482229608701917452794903965888643 (-16673611874024232614937/4132000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_7 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3504920695177897277649519137786599903275033754580204975965602367442119686481399056637482181181195777023110728621494109974991322387997634121671053372136581026990821332240387692305574969926325817194930262860804427929195726768711423378237039912755331 (-52125860040405378518691/12912500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_8 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3504908218697767044320697230299565758646566759681784948017556615012393420421512580787404277315719171971833978071643715117000174239128561467844352825259492229333766907769817615679497105885076085348885872663012226343986311761278652161487961638588547 (-417005395287892391776959/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_9 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3503440890865493880163519405620543867132227425510809890356498783897983484049189322023066324412288874355765729465700277379077232586973345203571538461383056697891478880414238943741514733859673628565783387465745594898397180962646017757446972396961923 (-41683081573586483304183/10330000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_10 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3504261343156983721868314331891398878082724131679089949648878672725665943369478359262954442953702628588428916722248217927147399703051916777331228223212365648303882655611519690159592090507893593354705883813343388091438840937431072975551192949174403 (-208464212868964394344923/51650000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_11 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3503884652435388452413404934332524262966814217488226691071601931200056505283554808479476720742664177198806702355043194233843717879240332136442795931482588493836455156596887650146820755998591930040750812955819095129647909459580584239185615774412931 (-26055225592398026940429/6456250000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_12 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3504940725268126969593352205715938792605448547941976766741944384319131778909931030429214159744814084199776508081925286534209875699426452701293694649803856399897519009969847368991241589277295285714760909238882181809555320193784487186730305427128451 (-83401854235399928304207/20660000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_13 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3504808250575136289576493567212846425424885066588422648473336559391651096422762070008323164513880463158702115839853071692489233176921046567415583613765113670275098576311138323283772521315303578633895187576339551077242712194255298036649934813085824 (-208496749859324076532071/51650000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_14 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3504982686874578137339997787362663571138203724530011685341225594941798953151125796881883704731023370833218154555823344994638331737287933762744701210574794253088023430558578042830854040710795512749261476653868059652805282359665668850109550581461123 (-417014248739024899366491/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_15 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3504220189005405833731649055263401583976419638143973359137841134783035468482038040031256276392755752776417062933018386472746966134326072682827607873171806288716346947012936581873515239648633620579657539584746193714753347961814770305715181115060480 (-1667694118956164487/413200000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_16 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3503580215901437344520862913990723843833544149713873561954482309303776216900098372675718287891937721183614558803987716813206293116691266559705444069836472091122324840151436793095755880630652503093768079353848001203703024459403812930285409689976963 (-26052961914187948714179/6456250000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_17 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3504940855502784073224468844062752484126076761157987610585674703863551417750222051576591666766022347138311513873377017558927925550476224096496725721860122211355501122137922255895377683937621698611504877300303721190784897683548344538342071940546691 (-208504634525089745629497/51650000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_18 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3504922726838545236193960876983105864505864296830373992012453353280604950051176890432390697562860561110186551259804038673991191878444648324352370615711644065822454054601946786831046068145421793839871673652683008343839374128485250494208248416682115 (-41700711726959842239/10330000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_19 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3503035001533823675950702229704182608987294703697568945145704411335247644719758225956311330879975817090564080268757981354303868770868009342901739046605274553152519132128566940036731282618766568243517507580161911965990182060800328182553531686154371 (-26048907275880626380821/6456250000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch30_20 : ReplayLeaf 138 10 := (decodeReplayLeaf 16 3503228504187034419507478926244184480480626967493045805262755845416708645816571809936519636915257291811775478556326253135170731466924414814604847693544232636207357619357064733159741409751585214788480113953928050671459190789464786498238033144283267 (-325629326809479789129/80703125000000000000:ℚ) true)

private def tree_relativeHlawka320b0r134Branch30 : ChartTree 138 10 :=
  .split 1 true
    (.split 2 true
      (.split 2 true
        (.leaf leaf_relativeHlawka320b0r134Branch30_0)
        (.split 1 true
          (.leaf leaf_relativeHlawka320b0r134Branch30_1)
          (.split 0 true
            (.leaf leaf_relativeHlawka320b0r134Branch30_2)
            (.split 0 false
              (.leaf leaf_relativeHlawka320b0r134Branch30_3)
              (.leaf leaf_relativeHlawka320b0r134Branch30_4)))))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_relativeHlawka320b0r134Branch30_5)
          (.split 0 true
            (.leaf leaf_relativeHlawka320b0r134Branch30_6)
            (.split 1 false
              (.leaf leaf_relativeHlawka320b0r134Branch30_7)
              (.leaf leaf_relativeHlawka320b0r134Branch30_8))))
        (.leaf leaf_relativeHlawka320b0r134Branch30_9)))
    (.split 2 true
      (.split 1 true
        (.split 2 true
          (.leaf leaf_relativeHlawka320b0r134Branch30_10)
          (.split 0 true
            (.leaf leaf_relativeHlawka320b0r134Branch30_11)
            (.split 1 false
              (.split 0 false
                (.leaf leaf_relativeHlawka320b0r134Branch30_12)
                (.leaf leaf_relativeHlawka320b0r134Branch30_13))
              (.leaf leaf_relativeHlawka320b0r134Branch30_14))))
        (.leaf leaf_relativeHlawka320b0r134Branch30_15))
      (.split 1 true
        (.split 2 true
          (.split 0 true
            (.leaf leaf_relativeHlawka320b0r134Branch30_16)
            (.split 1 false
              (.leaf leaf_relativeHlawka320b0r134Branch30_17)
              (.leaf leaf_relativeHlawka320b0r134Branch30_18)))
          (.leaf leaf_relativeHlawka320b0r134Branch30_19))
        (.leaf leaf_relativeHlawka320b0r134Branch30_20)))

private def supportIndex_relativeHlawka320b0r134Branch30 {n : ℕ} (start : ℕ) (h : start+n≤138)
    (j : Fin n) : Fin 138 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320b0r134Branch30_through48 : ∀ j : Fin 48, ((model_relativeHlawka320b0r134Branch30.support (supportIndex_relativeHlawka320b0r134Branch30 0 (by decide) j)).witness).Valid supportGridRelative2067d640n128 (2067/1427:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320b0r134Branch30_through96 : ∀ j : Fin 48, ((model_relativeHlawka320b0r134Branch30.support (supportIndex_relativeHlawka320b0r134Branch30 48 (by decide) j)).witness).Valid supportGridRelative2067d640n128 (2067/1427:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320b0r134Branch30_through138 : ∀ j : Fin 42, ((model_relativeHlawka320b0r134Branch30.support (supportIndex_relativeHlawka320b0r134Branch30 96 (by decide) j)).witness).Valid supportGridRelative2067d640n128 (2067/1427:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320b0r134Branch30 : ∀ j, ((model_relativeHlawka320b0r134Branch30.support j).witness).Valid supportGridRelative2067d640n128 (2067/1427:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht48 : j.val<48
  · let a : Fin 48 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320b0r134Branch30 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320b0r134Branch30_through48 a
    rwa [hEq] at hValid
  by_cases ht96 : j.val<96
  · let a : Fin 48 := ⟨j.val-48,by omega⟩
    have hEq : supportIndex_relativeHlawka320b0r134Branch30 48 (by decide) a=j := by
      apply Fin.ext
      change 48+(j.val-48)=j.val
      omega
    have hValid := support_relativeHlawka320b0r134Branch30_through96 a
    rwa [hEq] at hValid
  by_cases ht138 : j.val<138
  · let a : Fin 42 := ⟨j.val-96,by omega⟩
    have hEq : supportIndex_relativeHlawka320b0r134Branch30 96 (by decide) a=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have hValid := support_relativeHlawka320b0r134Branch30_through138 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320b0r134Branch30_0_valid : leaf_relativeHlawka320b0r134Branch30_0.Valid model_relativeHlawka320b0r134Branch30 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true false) leaf_relativeHlawka320b0r134Branch30_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_1_valid : leaf_relativeHlawka320b0r134Branch30_1.Valid model_relativeHlawka320b0r134Branch30 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka320b0r134Branch30_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_2_valid : leaf_relativeHlawka320b0r134Branch30_2.Valid model_relativeHlawka320b0r134Branch30 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true true).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320b0r134Branch30_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_3_valid : leaf_relativeHlawka320b0r134Branch30_3.Valid model_relativeHlawka320b0r134Branch30 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false false) leaf_relativeHlawka320b0r134Branch30_3 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_4_valid : leaf_relativeHlawka320b0r134Branch30_4.Valid model_relativeHlawka320b0r134Branch30 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false true) leaf_relativeHlawka320b0r134Branch30_4 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_5_valid : leaf_relativeHlawka320b0r134Branch30_5.Valid model_relativeHlawka320b0r134Branch30 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320b0r134Branch30_5 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_6_valid : leaf_relativeHlawka320b0r134Branch30_6.Valid model_relativeHlawka320b0r134Branch30 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320b0r134Branch30_6 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_7_valid : leaf_relativeHlawka320b0r134Branch30_7.Valid model_relativeHlawka320b0r134Branch30 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka320b0r134Branch30_7 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_8_valid : leaf_relativeHlawka320b0r134Branch30_8.Valid model_relativeHlawka320b0r134Branch30 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320b0r134Branch30_8 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_9_valid : leaf_relativeHlawka320b0r134Branch30_9.Valid model_relativeHlawka320b0r134Branch30 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true true) leaf_relativeHlawka320b0r134Branch30_9 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_10_valid : leaf_relativeHlawka320b0r134Branch30_10.Valid model_relativeHlawka320b0r134Branch30 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320b0r134Branch30_10 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_11_valid : leaf_relativeHlawka320b0r134Branch30_11.Valid model_relativeHlawka320b0r134Branch30 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true true).bisect 0 true false) leaf_relativeHlawka320b0r134Branch30_11 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_12_valid : leaf_relativeHlawka320b0r134Branch30_12.Valid model_relativeHlawka320b0r134Branch30 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320b0r134Branch30_12 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_13_valid : leaf_relativeHlawka320b0r134Branch30_13.Valid model_relativeHlawka320b0r134Branch30 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320b0r134Branch30_13 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_14_valid : leaf_relativeHlawka320b0r134Branch30_14.Valid model_relativeHlawka320b0r134Branch30 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320b0r134Branch30_14 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_15_valid : leaf_relativeHlawka320b0r134Branch30_15.Valid model_relativeHlawka320b0r134Branch30 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320b0r134Branch30_15 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_16_valid : leaf_relativeHlawka320b0r134Branch30_16.Valid model_relativeHlawka320b0r134Branch30 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320b0r134Branch30_16 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_17_valid : leaf_relativeHlawka320b0r134Branch30_17.Valid model_relativeHlawka320b0r134Branch30 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka320b0r134Branch30_17 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_18_valid : leaf_relativeHlawka320b0r134Branch30_18.Valid model_relativeHlawka320b0r134Branch30 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320b0r134Branch30_18 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_19_valid : leaf_relativeHlawka320b0r134Branch30_19.Valid model_relativeHlawka320b0r134Branch30 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320b0r134Branch30_19 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch30_20_valid : leaf_relativeHlawka320b0r134Branch30_20.Valid model_relativeHlawka320b0r134Branch30 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch30) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka320b0r134Branch30_20 (by decide +kernel)

private theorem valid_relativeHlawka320b0r134Branch30 : tree_relativeHlawka320b0r134Branch30.Valid model_relativeHlawka320b0r134Branch30 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) := by
  exact ⟨⟨⟨leaf_relativeHlawka320b0r134Branch30_0_valid,⟨leaf_relativeHlawka320b0r134Branch30_1_valid,⟨leaf_relativeHlawka320b0r134Branch30_2_valid,⟨leaf_relativeHlawka320b0r134Branch30_3_valid,leaf_relativeHlawka320b0r134Branch30_4_valid⟩⟩⟩⟩,⟨⟨leaf_relativeHlawka320b0r134Branch30_5_valid,⟨leaf_relativeHlawka320b0r134Branch30_6_valid,⟨leaf_relativeHlawka320b0r134Branch30_7_valid,leaf_relativeHlawka320b0r134Branch30_8_valid⟩⟩⟩,leaf_relativeHlawka320b0r134Branch30_9_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320b0r134Branch30_10_valid,⟨leaf_relativeHlawka320b0r134Branch30_11_valid,⟨⟨leaf_relativeHlawka320b0r134Branch30_12_valid,leaf_relativeHlawka320b0r134Branch30_13_valid⟩,leaf_relativeHlawka320b0r134Branch30_14_valid⟩⟩⟩,leaf_relativeHlawka320b0r134Branch30_15_valid⟩,⟨⟨⟨leaf_relativeHlawka320b0r134Branch30_16_valid,⟨leaf_relativeHlawka320b0r134Branch30_17_valid,leaf_relativeHlawka320b0r134Branch30_18_valid⟩⟩,leaf_relativeHlawka320b0r134Branch30_19_valid⟩,leaf_relativeHlawka320b0r134Branch30_20_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320b0r134Branch30 (p : ℝ) (hpa : (1033/320 : ℝ)≤p) (hpb : p≤(2067/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (60576233/51650000 : ℝ) (147685887/64562500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r134Branch30.orders model_relativeHlawka320b0r134Branch30.signs := by
    simpa only [model_relativeHlawka320b0r134Branch30,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r134Branch30.orders model_relativeHlawka320b0r134Branch30.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r134Branch30.orders model_relativeHlawka320b0r134Branch30.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r134Branch30.caps j).Valid (1033/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r134Branch00_3_valid
    · exact cap_relativeHlawka320b0r134Branch30_1_valid
    · exact cap_relativeHlawka320b0r134Branch30_2_valid
    · exact cap_relativeHlawka320b0r134Branch30_3_valid
    · exact cap_relativeHlawka320b0r134Branch30_4_valid
    · exact cap_relativeHlawka320b0r134Branch30_5_valid
    · exact cap_relativeHlawka320b0r134Branch30_6_valid
    · exact cap_relativeHlawka320b0r134Branch30_7_valid
    · exact cap_relativeHlawka320b0r134Branch30_8_valid
    · exact cap_relativeHlawka320b0r134Branch00_4_valid
  have hExtra : model_relativeHlawka320b0r134Branch30.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r134Branch30.extra.bound := by
    simp only [model_relativeHlawka320b0r134Branch30,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r134Branch30.signs i (model_relativeHlawka320b0r134Branch30.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r134Branch30 p (1033/320 : ℝ) (2067/640:ℚ) (2067/1427:ℚ) supportGridRelative2067d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2067d640n128,support_relativeHlawka320b0r134Branch30,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r134Branch30] using hRegion) tree_relativeHlawka320b0r134Branch30 valid_relativeHlawka320b0r134Branch30
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def cap_relativeHlawka320b0r134Branch80_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(997238488609/1000000000000:ℚ),(2510281/100000000:ℚ),(15041/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r134Branch80_1_valid : cap_relativeHlawka320b0r134Branch80_1.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r134Branch80_1) (p:=(1033/320:ℚ)) (caps:=![⟨(12153815401/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(22777449171/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22777449171/2000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r134Branch80_5 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9983456961457/10000000000000:ℚ),(324903/20000000:ℚ),(15041/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r134Branch80_5_valid : cap_relativeHlawka320b0r134Branch80_5.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r134Branch80_5) (p:=(1033/320:ℚ)) (caps:=![⟨(12153815401/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12153815401/10000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(22497136103/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22497136103/5000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r134Branch80_7 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9950240736457/10000000000000:ℚ),(3396047/100000000:ℚ),(300141/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r134Branch80_7_valid : cap_relativeHlawka320b0r134Branch80_7.Valid (1033/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r134Branch80_7) (p:=(1033/320:ℚ)) (caps:=![⟨(22497136103/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22497136103/5000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩,⟨(22777449171/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22777449171/2000000000000:ℚ),(12153815401/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0r134Branch80 : ChartReplay 128 35 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2067d640n128 (by decide) (2067/1427:ℚ) 703715760820575417377629528139359718001919758104141352840074316085174403641915244196081696696899651867568608071994941860942738510505617906329575750921550852597298361147468533737616694297610653288471263510816591550510942011889052300896820391996118753027884129116028711049150873588775279055306263024848243873533862348233510403204729201997916520448065224559409250157010446451107164091915453056729507419119812107479441499290104895488238276739680181536646574308339738829844911347770607646860449427795461987986875454081066624404809206550524523351342075627556705373426214531516349748419354555950470023008557854877468122067366177048759014723475220489114957978418867862386584220754447282641634302776717157891993590494355724211650457157281241741689137082313176970890168895636131060494076848999940610025044415903591720592394704449050768251579967679669868534539278492151201196034460524908767937631017268976548488385641 j.val
  caps := ![cap_relativeHlawka320b0r134Branch00_1,cap_relativeHlawka320b0r134Branch80_1,cap_relativeHlawka320b0r134Branch00_0,cap_relativeHlawka320b0r134Branch00_2,cap_relativeHlawka320b0r134Branch00_3,cap_relativeHlawka320b0r134Branch80_5,cap_relativeHlawka320b0r134Branch00_4,cap_relativeHlawka320b0r134Branch80_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r134Branch80_0 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3503661169764161441321327157925770313733525010127877061384788507536603700541586945652713144292930688215829031342424404250860308254811179225739073542357892101966517269791575341174880116118023658363300276440890423238467669470622603330595671734923520 (-416857014977246880800331/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch80_1 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3504796268986702924867050738198097340439094172585002490382880811746185699220298495289935755000796216152805821065710138949588787250946814078229992924411204355205675710413783148764457537356055313313499839452537854534853845575888240763562648887124097 (-416992072784210354103879/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch80_2 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3504646030286511662051568767522427306738640985955951527122624208242484895134788470519530153784994878708404317493075154584394964630702993096675568390423539361500436556426410536039825015078855772853137231963232332795857020994113511137638665421897859 (-416974192926881386324443/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch80_3 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3504850238228518676694316734649733261279604802035814085151146947812106493001844763576932667993886729843223562052974957456417723679525122413237593572969646576789187689073375101015634396296899439640317065540320499510102034990974918589484345765310726 (-416998491463176756922119/103300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r134Branch80_4 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3501078642564921321351076929740230098685038212929998098016064385800521466590493402046488643098430790508657832554898434764014739997314349502020709285497329528873082485821028997909855269249839734363286115303928930880139315624977142831166777185448195 (-20827488034604459791671/5165000000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r134Branch80 : ChartTree 35 8 :=
  .split 2 false
    (.leaf leaf_relativeHlawka320b0r134Branch80_0)
    (.split 0 false
      (.leaf leaf_relativeHlawka320b0r134Branch80_1)
      (.split 1 false
        (.split 0 true
          (.leaf leaf_relativeHlawka320b0r134Branch80_2)
          (.leaf leaf_relativeHlawka320b0r134Branch80_3))
        (.leaf leaf_relativeHlawka320b0r134Branch80_4)))

private theorem support_relativeHlawka320b0r134Branch80 : ∀ j, ((model_relativeHlawka320b0r134Branch80.support j).witness).Valid supportGridRelative2067d640n128 (2067/1427:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r134Branch80_0_valid : leaf_relativeHlawka320b0r134Branch80_0.Valid model_relativeHlawka320b0r134Branch80 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch80) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320b0r134Branch80_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch80_1_valid : leaf_relativeHlawka320b0r134Branch80_1.Valid model_relativeHlawka320b0r134Branch80 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch80) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320b0r134Branch80_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch80_2_valid : leaf_relativeHlawka320b0r134Branch80_2.Valid model_relativeHlawka320b0r134Branch80 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch80) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320b0r134Branch80_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch80_3_valid : leaf_relativeHlawka320b0r134Branch80_3.Valid model_relativeHlawka320b0r134Branch80 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch80) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320b0r134Branch80_3 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r134Branch80_4_valid : leaf_relativeHlawka320b0r134Branch80_4.Valid model_relativeHlawka320b0r134Branch80 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r134Branch80) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320b0r134Branch80_4 (by decide +kernel)

private theorem valid_relativeHlawka320b0r134Branch80 : tree_relativeHlawka320b0r134Branch80.Valid model_relativeHlawka320b0r134Branch80 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) := by
  exact ⟨leaf_relativeHlawka320b0r134Branch80_0_valid,⟨leaf_relativeHlawka320b0r134Branch80_1_valid,⟨⟨leaf_relativeHlawka320b0r134Branch80_2_valid,leaf_relativeHlawka320b0r134Branch80_3_valid⟩,leaf_relativeHlawka320b0r134Branch80_4_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320b0r134Branch80 (p : ℝ) (hpa : (1033/320 : ℝ)≤p) (hpb : p≤(2067/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (60576233/51650000 : ℝ) (147685887/64562500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r134Branch80.orders model_relativeHlawka320b0r134Branch80.signs := by
    simpa only [model_relativeHlawka320b0r134Branch80,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r134Branch80.orders model_relativeHlawka320b0r134Branch80.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r134Branch80.orders model_relativeHlawka320b0r134Branch80.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r134Branch80.caps j).Valid (1033/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r134Branch00_1_valid
    · exact cap_relativeHlawka320b0r134Branch80_1_valid
    · exact cap_relativeHlawka320b0r134Branch00_0_valid
    · exact cap_relativeHlawka320b0r134Branch00_2_valid
    · exact cap_relativeHlawka320b0r134Branch00_3_valid
    · exact cap_relativeHlawka320b0r134Branch80_5_valid
    · exact cap_relativeHlawka320b0r134Branch00_4_valid
    · exact cap_relativeHlawka320b0r134Branch80_7_valid
  have hExtra : model_relativeHlawka320b0r134Branch80.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r134Branch80.extra.bound := by
    simp only [model_relativeHlawka320b0r134Branch80,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r134Branch80.signs i (model_relativeHlawka320b0r134Branch80.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r134Branch80 p (1033/320 : ℝ) (2067/640:ℚ) (2067/1427:ℚ) supportGridRelative2067d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2067d640n128,support_relativeHlawka320b0r134Branch80,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r134Branch80] using hRegion) tree_relativeHlawka320b0r134Branch80 valid_relativeHlawka320b0r134Branch80
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 12000000

private theorem expandRegion0 (X : Matrix3) :
    ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/8:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false) j
      a.loM=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/8:ℚ),(1/8:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion1 (X : Matrix3) :
    (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) j
      a.loM=((![(0:ℚ),(0:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion2 (X : Matrix3) :
    ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(1/16:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/16:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) j
      a.loM=((![(0:ℚ),(1/16:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/16:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion3 (X : Matrix3) :
    (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(1/16:ℚ),(1/16:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/16:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) j
      a.loM=((![(1/16:ℚ),(1/16:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/16:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion4 (X : Matrix3) :
    (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(1/8:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/4:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) j
      a.loM=((![(0:ℚ),(1/8:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/8:ℚ),(1/4:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H
theorem solution (p : ℝ) (ha : (1033/320 : ℝ)≤p) (hb : p≤(2067/640 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let R : Fin 5 → Prop := ![(∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/8:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(0:ℚ),(1/16:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/16:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(1/16:ℚ),(1/16:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/16:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(0:ℚ),(1/8:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/4:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0))]
    OrderedChart p (60576233/51650000 : ℝ) (147685887/64562500 : ℝ) (709413/1000000 : ℝ) X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) →
    ((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) → R i → False := by
  intro R h he hr
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320b0r134Branch00 p ha hb X h he ((expandRegion0 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r134Branch10 p ha hb X h he ((expandRegion1 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r134Branch20 p ha hb X h he ((expandRegion2 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r134Branch30 p ha hb X h he ((expandRegion3 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r134Branch80 p ha hb X h he ((expandRegion4 X).mpr hr)

#print axioms solution
