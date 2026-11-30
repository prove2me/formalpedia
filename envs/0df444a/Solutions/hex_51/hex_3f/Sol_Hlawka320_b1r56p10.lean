-- Prove2me | solution 1 for Hlawka320.b1r56p10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:37:06.231629+00:00
-- url     : https://prove2.me/submissions/8fe842d8-2c4c-432a-9d38-ce22a847b811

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

def gridExponentsRelative1041d320n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112994341511, 10112994341514), (10226378115713, 10226378115716), (10340149653635, 10340149653638),
  (10454307306170, 10454307306173), (10568849443681, 10568849443684), (10683774455636, 10683774455639), (10799080750236, 10799080750239),
  (10914766754061, 10914766754064), (11030830911726, 11030830911729), (11147271685542, 11147271685545), (11264087555188, 11264087555191),
  (11381277017392, 11381277017395), (11498838585619, 11498838585622), (11616770789766, 11616770789769), (11735072175866, 11735072175869),
  (11853741305801, 11853741305804), (11972776757017, 11972776757020), (12092177122253, 12092177122256), (12211941009268, 12211941009271),
  (12332067040586, 12332067040589), (12452553853233, 12452553853236), (12573400098494, 12573400098497), (12694604441666, 12694604441669),
  (12816165561823, 12816165561826), (12938082151581, 12938082151584), (13060352916875, 13060352916878), (13182976576735, 13182976576738),
  (13305951863068, 13305951863071), (13429277520454, 13429277520457), (13552952305929, 13552952305932), (13676974988794, 13676974988797),
  (13801344350409, 13801344350412), (13926059184003, 13926059184006), (14051118294487, 14051118294490), (14176520498267, 14176520498270),
  (14302264623067, 14302264623070), (14428349507746, 14428349507749), (14554774002131, 14554774002134), (14681536966847, 14681536966850),
  (14808637273149, 14808637273152), (14936073802762, 14936073802765), (15063845447721, 15063845447724), (15191951110219, 15191951110222),
  (15320389702449, 15320389702452), (15449160146463, 15449160146466), (15578261374020, 15578261374023), (15707692326444, 15707692326447),
  (15837451954487, 15837451954490), (15967539218191, 15967539218194), (16097953086750, 16097953086753), (16228692538383, 16228692538386),
  (16359756560204, 16359756560207), (16491144148093, 16491144148096), (16622854306576, 16622854306579), (16754886048698, 16754886048701),
  (16887238395910, 16887238395913), (17019910377948, 17019910377951), (17152901032719, 17152901032722), (17286209406191, 17286209406194),
  (17419834552278, 17419834552281), (17553775532737, 17553775532740), (17688031417059, 17688031417062), (17822601282364, 17822601282367),
  (17957484213301, 17957484213304), (18092679301947, 18092679301950), (18228185647707, 18228185647710), (18364002357219, 18364002357222),
  (18500128544259, 18500128544262), (18636563329647, 18636563329650), (18773305841157, 18773305841160), (18910355213423, 18910355213426),
  (19047710587858, 19047710587861), (19185371112559, 19185371112562), (19323335942229, 19323335942232), (19461604238088, 19461604238091),
  (19600175167795, 19600175167798), (19739047905364, 19739047905367), (19878221631086, 19878221631089), (20017695531453, 20017695531456),
  (20157468799076, 20157468799079), (20297540632616, 20297540632619), (20437910236706, 20437910236709), (20578576821878, 20578576821881),
  (20719539604496, 20719539604499), (20860797806679, 20860797806682), (21002350656236, 21002350656239), (21144197386598, 21144197386601),
  (21286337236750, 21286337236753), (21428769451166, 21428769451169), (21571493279741, 21571493279744), (21714507977733, 21714507977736),
  (21857812805696, 21857812805699), (22001407029421, 22001407029424), (22145289919873, 22145289919876), (22289460753133, 22289460753136),
  (22433918810338, 22433918810341), (22578663377626, 22578663377629), (22723693746076, 22723693746079), (22869009211652, 22869009211655),
  (23014609075153, 23014609075156), (23160492642150, 23160492642153), (23306659222942, 23306659222945), (23453108132497, 23453108132500),
  (23599838690401, 23599838690404), (23746850220812, 23746850220815), (23894142052403, 23894142052406), (24041713518317, 24041713518320),
  (24189563956117, 24189563956120), (24337692707739, 24337692707742), (24486099119442, 24486099119445), (24634782541766, 24634782541769),
  (24783742329483, 24783742329486), (24932977841551, 24932977841554), (25082488441073, 25082488441076), (25232273495251, 25232273495254),
  (25382332375342, 25382332375345), (25532664456617, 25532664456620), (25683269118322, 25683269118325), (25834145743627, 25834145743630),
  (25985293719599, 25985293719602), (26136712437148, 26136712437151), (26288401290998, 26288401291001), (26440359679644, 26440359679647),
  (26592587005312, 26592587005315), (26745082673923, 26745082673926), (26897846095056, 26897846095059), (27050876681910, 27050876681913),
  (27204173851269, 27204173851272)
]

def supportGridRelative1041d320n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative1041d320n128[i.val]!⟩

theorem supportGridValidRelative1041d320n128 : supportGridRelative1041d320n128.Valid (1041/721:ℚ) (1041/721:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2081/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2375994405899/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (82180878559/500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12375994405899/10000000000000 : ℝ) ^ (2081/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12375994405899/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(2081/640:ℚ)) ⟨12375994405899, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14019611977079/10000000000000 : ℝ) ^ (2081/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14019611977079/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(2081/640:ℚ)) ⟨14019611977079, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2081/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(3196452247/2705300000:ℚ),(3062994999/1352650000:ℚ),(71317/100000:ℚ),(2375994405899/10000000000000:ℚ),(82180878559/500000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560100_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000000313/5000000000000:ℚ),(11961/20000000:ℚ),(284689/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560100_0_valid : cap_relativeHlawka320Band1BoxCap560100_0.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560100_0) (p:=(2081/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(1215426271/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1215426271/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560100_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(284689/100000000:ℚ),(284689/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560100_1_valid : cap_relativeHlawka320Band1BoxCap560100_1.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560100_1) (p:=(2081/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560100_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997188959873/10000000000000:ℚ),(127393/25000000:ℚ),(56933/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560100_2_valid : cap_relativeHlawka320Band1BoxCap560100_2.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560100_2) (p:=(2081/640:ℚ)) (caps:=![⟨(1215426271/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1215426271/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560100_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973340189937/10000000000000:ℚ),(1208737/50000000:ℚ),(284461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560100_3_valid : cap_relativeHlawka320Band1BoxCap560100_3.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560100_3) (p:=(2081/640:ℚ)) (caps:=![⟨(11575678711/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560100_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(675541/50000000:ℚ),(284689/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560100_4_valid : cap_relativeHlawka320Band1BoxCap560100_4.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560100_4) (p:=(2081/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560100_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973340189937/10000000000000:ℚ),(284461/100000000:ℚ),(1208737/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560100_5_valid : cap_relativeHlawka320Band1BoxCap560100_5.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560100_5) (p:=(2081/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110246372733/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(110246372733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560100_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(284689/100000000:ℚ),(675541/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560100_6_valid : cap_relativeHlawka320Band1BoxCap560100_6.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560100_6) (p:=(2081/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110246372733/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(110246372733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560100_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973340189937/10000000000000:ℚ),(675003/50000000:ℚ),(1208737/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560100_7_valid : cap_relativeHlawka320Band1BoxCap560100_7.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560100_7) (p:=(2081/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110246372733/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(110246372733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560100_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(675541/50000000:ℚ),(675541/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560100_8_valid : cap_relativeHlawka320Band1BoxCap560100_8.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560100_8) (p:=(2081/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110246372733/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(110246372733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560100_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9973340189937/10000000000000:ℚ),(1208737/50000000:ℚ),(675003/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560100_9_valid : cap_relativeHlawka320Band1BoxCap560100_9.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560100_9) (p:=(2081/640:ℚ)) (caps:=![⟨(11575678711/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(110246372733/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(110246372733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560100 : ChartReplay 128 52 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1041d320n128 (by decide) (1041/721:ℚ) 86993686694885401306060034434209590021753101968099885896257816787686281799085339673808493812501479715125222222644809922142207362251464110952571265254243296736571413872350360563643127219137477979277544890442699362447337710104900248465549146577000975537865743029798132661590788621542036782024028256756497909824307577608351660706363875022410835097878362662677757918388857374852363854066673749198610890034704800591414327846954109104518043398588047106438470106131074973811868862620902522244764757765167568191592609982794666993874429432012197041084983720536748914547966079230430517983149400066920810288568918683246538057288583051092222518644621412195505405895779028835681273613465980782613366057256805757296346055037973066518093692977809849927769177090232011038141055785519765049817674615372739786888694752742382532117661460816792093270734710871409141578460014365883837952320553447154349136196041262951254398172786232923713827216614244648275440117182423324244700416641917060838461065223733334828574376970237624840270682640295523338860942796887672513013704327876947279419169336285451560842038028521413204865234726262616691712160338062759612171898789279330526707051459579037468858693142961108519573047456789212391719909824439530386981882286065644773534043800595273030810779044569957237916422135667187128344375384499085115580523286649018078872498369856172 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560100_0,cap_relativeHlawka320Band1BoxCap560100_1,cap_relativeHlawka320Band1BoxCap560100_2,cap_relativeHlawka320Band1BoxCap560100_3,cap_relativeHlawka320Band1BoxCap560100_4,cap_relativeHlawka320Band1BoxCap560100_5,cap_relativeHlawka320Band1BoxCap560100_6,cap_relativeHlawka320Band1BoxCap560100_7,cap_relativeHlawka320Band1BoxCap560100_8,cap_relativeHlawka320Band1BoxCap560100_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560100_0 : ReplayLeaf 52 10 := (decodeReplayLeaf 16 3549976807310974301875669677447347539236072471484464386232187982849785074246849524579746972747488680047345677921264142907566481789108818096202023888575776778468290252279930365029425716065752512877011499545129931739392873148745897281448981268996225 (-44245146379757807858007/10821200000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560100_1 : ReplayLeaf 52 10 := (decodeReplayLeaf 16 3550335629837644006195978834705274108813283402250031906061929144592274673118893093130963171106043937870087719223586635562950451233606815606981794823159661134621824527555650404382179758983404546180998872228558665776370697500123605076481382507290882 (-221248090184517016248873/54106000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560100_2 : ReplayLeaf 52 10 := (decodeReplayLeaf 16 3545861704716358030745091331185904996331451216935457713924894273525198833693666028544332928196010400816849508545358228877295275185541098728283244874608058445585735405040372374835070410237236627165622308088696461961279928691505299086492462382522625 (-27621161798606461773754713/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560100_3 : ReplayLeaf 52 10 := (decodeReplayLeaf 16 3546778556700878560117804794755610038462039371471591785978005157407303244329661016476374402085331624684013240091386579894640940080073210563047400004579304626951413071426905412951625654992449948025690543023423246991154096118967504627177321668485377 (-27628303187374924387976919/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560100_4 : ReplayLeaf 52 10 := (decodeReplayLeaf 16 3549296383322575406930534169142917061684252528270994351171225918406935838883353794751778878757367524963097158569376166461850356486997098724474506308326436479397184218818716451498931537337792937719979979703879610524325673574475532631316634783420546 (-552958329368021767377/135265000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560100_5 : ReplayLeaf 52 10 := (decodeReplayLeaf 16 3547179054317753624121167054536310307768821787159777684407472452460237656220559514437767343077356639610890598341414415648275092256681526315714458907486650969271428849936275095394944293491906690251938731529136786097514585246981709482619490507890950 (-27631423034993372281173081/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560100_6 : ReplayLeaf 52 10 := (decodeReplayLeaf 16 3547104664281736718081530903371026117236827688794428102173756532856094451663774609291762928163389138904040880377368049754076838009267643332860025167883033540988398138635972767796895930143867274056413443711620282986225138268552651280481353713000710 (-1726927724309707735723023/422703125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560100_7 : ReplayLeaf 52 10 := (decodeReplayLeaf 16 3549499940091298358212347969185349768309087349008599937937663818310414383181887482962838317735188009292067956991442272750691984365329845001280284847999064908165858504536255569258720503725955044554549803182130310699361737056345512720804328175980672 (-27649501579582121673648081/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560100_8 : ReplayLeaf 52 10 := (decodeReplayLeaf 16 3543732602498552841276012385843269344924385210985047951669556191044439123774716606058561075124491634453792130499367312112837028672152891672391902190195960257995781576189190993095576263041311586931825413609524765787493477353040517914066307021246592 (-110418304360663357761/27053000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560100_9 : ReplayLeaf 52 10 := (decodeReplayLeaf 16 3543827231000251231112550517823607426494243519354961052765712631410595546679124165620040024668984359442724315823997488874048118029959575476790925046745001321926709292335321790167321040712104783346874960086512882517041074973288967842693863742054665 (-27605313317939892153573081/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560100_10 : ReplayLeaf 52 10 := (decodeReplayLeaf 16 3547104091249246430715878472454332903382548146474553022559337905911001629494533595352896233234214933729057817194710771282596227756453288553583888724755073146940291351044244949016639967989138740353261905372583611387510068520796630525956133564887168 (-13815419449626904280576397/3381625000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560100_11 : ReplayLeaf 52 10 := (decodeReplayLeaf 16 3548196994442954626434505792213252742070180106945609428094613774517551064893914421902575230189234087244928365948416473779561362952889570160037502234219483846194232847607199455368202273040101977449088998919308878959242522597613562272085272413544713 (-863729761143612928803699/211351562500000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560100 : ChartTree 52 10 :=
  .split 0 false
    (.split 2 true
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.split 0 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560100_0)
                (.leaf leaf_relativeHlawka320Band1BoxCap560100_1))
              (.leaf leaf_relativeHlawka320Band1BoxCap560100_2))
            (.leaf leaf_relativeHlawka320Band1BoxCap560100_3))
          (.leaf leaf_relativeHlawka320Band1BoxCap560100_4))
        (.leaf leaf_relativeHlawka320Band1BoxCap560100_5))
      (.leaf leaf_relativeHlawka320Band1BoxCap560100_6))
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560100_7)
            (.leaf leaf_relativeHlawka320Band1BoxCap560100_8))
          (.leaf leaf_relativeHlawka320Band1BoxCap560100_9))
        (.leaf leaf_relativeHlawka320Band1BoxCap560100_10))
      (.leaf leaf_relativeHlawka320Band1BoxCap560100_11))

private theorem support_relativeHlawka320Band1BoxCap560100 : ∀ j, ((model_relativeHlawka320Band1BoxCap560100.support j).witness).Valid supportGridRelative1041d320n128 (1041/721:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band1BoxCap560100_0_valid : leaf_relativeHlawka320Band1BoxCap560100_0.Valid model_relativeHlawka320Band1BoxCap560100 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560100) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560100_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560100_1_valid : leaf_relativeHlawka320Band1BoxCap560100_1.Valid model_relativeHlawka320Band1BoxCap560100 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560100) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560100_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560100_2_valid : leaf_relativeHlawka320Band1BoxCap560100_2.Valid model_relativeHlawka320Band1BoxCap560100 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560100_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560100_3_valid : leaf_relativeHlawka320Band1BoxCap560100_3.Valid model_relativeHlawka320Band1BoxCap560100 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560100_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560100_4_valid : leaf_relativeHlawka320Band1BoxCap560100_4.Valid model_relativeHlawka320Band1BoxCap560100 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560100_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560100_5_valid : leaf_relativeHlawka320Band1BoxCap560100_5.Valid model_relativeHlawka320Band1BoxCap560100 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560100) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560100_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560100_6_valid : leaf_relativeHlawka320Band1BoxCap560100_6.Valid model_relativeHlawka320Band1BoxCap560100 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560100) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560100_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560100_7_valid : leaf_relativeHlawka320Band1BoxCap560100_7.Valid model_relativeHlawka320Band1BoxCap560100 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560100_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560100_8_valid : leaf_relativeHlawka320Band1BoxCap560100_8.Valid model_relativeHlawka320Band1BoxCap560100 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560100_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560100_9_valid : leaf_relativeHlawka320Band1BoxCap560100_9.Valid model_relativeHlawka320Band1BoxCap560100 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560100_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560100_10_valid : leaf_relativeHlawka320Band1BoxCap560100_10.Valid model_relativeHlawka320Band1BoxCap560100 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560100) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560100_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560100_11_valid : leaf_relativeHlawka320Band1BoxCap560100_11.Valid model_relativeHlawka320Band1BoxCap560100 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560100) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560100_11 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560100 : tree_relativeHlawka320Band1BoxCap560100.Valid model_relativeHlawka320Band1BoxCap560100 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560100_0_valid,leaf_relativeHlawka320Band1BoxCap560100_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560100_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560100_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560100_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560100_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560100_6_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560100_7_valid,leaf_relativeHlawka320Band1BoxCap560100_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560100_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560100_10_valid⟩,leaf_relativeHlawka320Band1BoxCap560100_11_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560100 (p : ℝ) (hpa : (2081/640 : ℝ)≤p) (hpb : p≤(1041/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3196452247/2705300000 : ℝ) (3062994999/1352650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560100.orders model_relativeHlawka320Band1BoxCap560100.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560100,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560100.orders model_relativeHlawka320Band1BoxCap560100.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560100.orders model_relativeHlawka320Band1BoxCap560100.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560100.caps j).Valid (2081/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560100_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_9_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560100.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560100.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560100,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560100.signs i (model_relativeHlawka320Band1BoxCap560100.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560100 p (2081/640 : ℝ) (1041/320:ℚ) (1041/721:ℚ) supportGridRelative1041d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1041d320n128,support_relativeHlawka320Band1BoxCap560100,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560100 valid_relativeHlawka320Band1BoxCap560100
private def model_relativeHlawka320Band1BoxCap560101 : ChartReplay 128 102 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1041d320n128 (by decide) (1041/721:ℚ) 1156518382820306228383043646554726233471341264538058229493070992741345532525168008644907561988026241037555254097272596551167520466330929412170311600356103940434532512205178340660144905665949812125487930061686879117994932777888556522287203838814355021290481429336121550334937933470500418480094686257100357168466296107116317454258201629958333530828218498732580360715826831687966524478550279226041957232770905791722060567864688281893776323590767760683491682118782245886222583993047988907853404671547646307741090786223494943944774404797928072654329817558355900836725281050352406430008450049065077818651902097005736597112194847371785594584092422268560327148157598647520545267432197031159142523352802265529395383733555466479403726440434884365717326929024875320882272050978094801299188664254183901668348291727231187114499459699448088390460936735365270092999801074843739344318788337942474312176432723219818206034121940736962895331715399187733699009449857975994135322372778031016567251980593131976591337260390002259507291208453620490197854236685281725210333968878437166311938325554773183227558278755450010679320120004910326826763229097656272748062131486343930301923352363294825608464140652982782156156283262190439740091388451890299507293355143199252449870884283733780872849348398346975307499285488146084159452526792955196233002365941416456075143139433104341242458701860493898390676707655038820488779300914677933578954047198080225323691618489245128494448885053994483687059148350741483437698088592877334071408891349411959588902802899764942138427958759284681217011012648250636477361133416325366748012220324604112125120536563810614182711038304474529253939633642429782263968343366224626869504749870336008338332457637083117879365337403424369052525202945365698211345562556862631116218439156074042377299025711881140581798711178493018717262074801583605034081796894088244532434903015426169274711745343047551049361562408881603937178010396186716091688246396886263352450960145834033561101357645609376914620413245057191905266742811826565991826378168675985389765513289459369795672664745547130604184455398922610400281421789965599024700087107154422726522045587792286764995945498788255606138039957503137352933533567262665075829271202216949459139509567911998394067540554422301865693119318104908614260853152826552401215023918606294363281517777641672895080490357132242715223688365151460672549621240374024997807613520744170634527641495887893540451179073488001473690091164085200701494269670059042693457210823158532399358410057531144514186329671464236396224040819053979964774192638453390618139133962013193277273091459687223504755148959721666761535122395734386500404893431608 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560100_0,cap_relativeHlawka320Band1BoxCap560100_1,cap_relativeHlawka320Band1BoxCap560100_2,cap_relativeHlawka320Band1BoxCap560100_5,cap_relativeHlawka320Band1BoxCap560100_6,cap_relativeHlawka320Band1BoxCap560100_3,cap_relativeHlawka320Band1BoxCap560100_4,cap_relativeHlawka320Band1BoxCap560100_9,cap_relativeHlawka320Band1BoxCap560100_8,cap_relativeHlawka320Band1BoxCap560100_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560101_0 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3550376914223878211982255372133747418740868707102434026781570157212798799267012301418083610854596922229731674843342441703308061882316668932446407883817276060361430256051783121075750047341667254173501491982054765082729050068548002785149092476297345 (-44250133795678230524673/10821200000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560101_1 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3550249206119329902779415541054645085304946785414068706478332314026373135766626555591951049444812626410443338236544356377832603411427567366032253795069803719297778407177162608801516359741810748768287062873248784045858962189216072329107785748521218 (-27655338285766847917856787/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560101_2 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3550012673935482930789052435742896503653899713876252469312988949355473770595533169722420174731406658720498737114443283512537189160070274782149071236406089868303012899950988531814972948707275920724125755984861084687828802641351463443395848324194562 (-27653496018013651426818213/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560101_3 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3550337765686016757285933268354783447371193264497446145816740532357130142458875407961917155701286408176211362860203489224653702685629088328875515370416704821455631652635180768021290948012623260248487111630404667688725949971169280686215380304863490 (-553120575367199407521/135265000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560101_4 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3545047373453742275960774248773767736411209365049667288419660106923598218677545227117401830687371153125235580710886989850245610759047759618537135458317796759094192233402125579911955561228634101763287062944357199260587826175191610021781928148672769 (-27614818357633075534292493/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560101_5 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3550432628610096758404362879198568089171393104447439039913712671306709665407014387016091533613989784679343487168709004164234423516529309251205273444520424342967245351344535292483086742505682138116249515950141676609945520940829303225637966465147137 (-27656767568828303714642493/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560101_6 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3549315085019305248687282956584778375793562223629965714244489184733961237626071717161954001123849349572399794009107046116718910070550820758967126882109272663920408553352608077253447964254637814682872310377752793845258654043915890365661325666492544 (-27648062138671404699829713/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560101_7 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3548159695237220484849800350952323745762369717997828541292966374727700503504271744134934199439118894857240329440003948499112849414464668720280358233854574144051467977601457671544323199142921378941449127609865661260745659879396192711804923909320832 (-27639062227325610561551919/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560101_8 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3546532673668666152393485771132560392158764911564798572324647278232726746206403851251654399822465755799993163991439725847382137999314406156329628939217631838905457729423626787125201141473140499946621389394289313956971692187210888408091243711242501 (-27626388251054408350354713/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560101_9 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3549083996644116124905498495598362424014073785830669553368815241329374999730861671286297663058258169223408041944135124565576066479537843168737311805565546821001046674884450094644748050996337701769970016401920473318010325170714974590268182896517377 (-27646261999819503920845287/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560101_10 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3548919979117225864255104323191217013978612468659301876973658350752312370330116470033340036097155466832717915417304683949086366168505450539493278864309281040761396076364938572918974223412649468960968761581372833582080090427530009570056869254996229 (-27644984153930723423726919/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560101_11 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3549804350578317751184677206099676888707638304214637596843226586357320849228822277158940021370252110763203304793147519168801359556014179483828667635646110918900732452279388879104703723456933326832857657760567539404908783517636555833051981121528070 (-27651873358615597225601919/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560101_12 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3549256245001321382537190732911723596193215024331116179863978798397140547536703276630745642023247602641692764736648676732162359113596757183718399874060755205730479028956635453188496488628711839783819869773026616612422421658428187201946752036548738 (-3455950413232793053119579/845406250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560101_13 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3547995547475674017549389819551775810284885468029831805909456860966508024069377560602226788053048503809841968146592938524236895947704314010275008099268992568251917351946422108003085141643533083346882445747018670978602487920034808343338951839424642 (-13818891432376580501876397/3381625000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560101_14 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3545979098236080164405390963739127457086679468456565920744362207695704203173946458546207272524813294892944283245724744113748996414339771194507363900701566415178787225768670695407561209896258862771605637181216085592816787888437402835806452603154562 (-27622075642068469527348081/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560101_15 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3543540558473500218820601353180222456975197964533794280477628041678912599261027918476977440733202324186511821047616749474058553319206345292617682761736350181057564985997620003218151090397501476858037239481376338754788282769071093311956039858688130 (-552061604592461911719/135265000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560101 : ChartTree 102 10 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560101_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560101_1)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band1BoxCap560101_2)
                    (.leaf leaf_relativeHlawka320Band1BoxCap560101_3))))
              (.leaf leaf_relativeHlawka320Band1BoxCap560101_4))
            (.leaf leaf_relativeHlawka320Band1BoxCap560101_5))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560101_6)
              (.leaf leaf_relativeHlawka320Band1BoxCap560101_7))
            (.leaf leaf_relativeHlawka320Band1BoxCap560101_8)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560101_9)
          (.leaf leaf_relativeHlawka320Band1BoxCap560101_10)))
      (.leaf leaf_relativeHlawka320Band1BoxCap560101_11))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560101_12)
          (.leaf leaf_relativeHlawka320Band1BoxCap560101_13))
        (.leaf leaf_relativeHlawka320Band1BoxCap560101_14))
      (.leaf leaf_relativeHlawka320Band1BoxCap560101_15))

private def supportIndex_relativeHlawka320Band1BoxCap560101 {n : ℕ} (start : ℕ) (h : start+n≤102)
    (j : Fin n) : Fin 102 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560101_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560101.support (supportIndex_relativeHlawka320Band1BoxCap560101 0 (by decide) j)).witness).Valid supportGridRelative1041d320n128 (1041/721:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560101_through102 : ∀ j : Fin 38, ((model_relativeHlawka320Band1BoxCap560101.support (supportIndex_relativeHlawka320Band1BoxCap560101 64 (by decide) j)).witness).Valid supportGridRelative1041d320n128 (1041/721:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560101 : ∀ j, ((model_relativeHlawka320Band1BoxCap560101.support j).witness).Valid supportGridRelative1041d320n128 (1041/721:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560101 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560101_through64 a
    rwa [hEq] at hValid
  by_cases ht102 : j.val<102
  · let a : Fin 38 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560101 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560101_through102 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560101_0_valid : leaf_relativeHlawka320Band1BoxCap560101_0.Valid model_relativeHlawka320Band1BoxCap560101 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560101) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560101_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560101_1_valid : leaf_relativeHlawka320Band1BoxCap560101_1.Valid model_relativeHlawka320Band1BoxCap560101 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560101) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560101_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560101_2_valid : leaf_relativeHlawka320Band1BoxCap560101_2.Valid model_relativeHlawka320Band1BoxCap560101 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560101) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560101_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560101_3_valid : leaf_relativeHlawka320Band1BoxCap560101_3.Valid model_relativeHlawka320Band1BoxCap560101 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560101) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560101_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560101_4_valid : leaf_relativeHlawka320Band1BoxCap560101_4.Valid model_relativeHlawka320Band1BoxCap560101 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560101) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560101_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560101_5_valid : leaf_relativeHlawka320Band1BoxCap560101_5.Valid model_relativeHlawka320Band1BoxCap560101 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560101) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560101_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560101_6_valid : leaf_relativeHlawka320Band1BoxCap560101_6.Valid model_relativeHlawka320Band1BoxCap560101 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560101) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560101_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560101_7_valid : leaf_relativeHlawka320Band1BoxCap560101_7.Valid model_relativeHlawka320Band1BoxCap560101 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560101) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560101_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560101_8_valid : leaf_relativeHlawka320Band1BoxCap560101_8.Valid model_relativeHlawka320Band1BoxCap560101 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560101) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560101_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560101_9_valid : leaf_relativeHlawka320Band1BoxCap560101_9.Valid model_relativeHlawka320Band1BoxCap560101 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560101) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560101_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560101_10_valid : leaf_relativeHlawka320Band1BoxCap560101_10.Valid model_relativeHlawka320Band1BoxCap560101 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560101) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560101_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560101_11_valid : leaf_relativeHlawka320Band1BoxCap560101_11.Valid model_relativeHlawka320Band1BoxCap560101 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560101) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560101_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560101_12_valid : leaf_relativeHlawka320Band1BoxCap560101_12.Valid model_relativeHlawka320Band1BoxCap560101 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560101) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560101_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560101_13_valid : leaf_relativeHlawka320Band1BoxCap560101_13.Valid model_relativeHlawka320Band1BoxCap560101 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560101) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560101_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560101_14_valid : leaf_relativeHlawka320Band1BoxCap560101_14.Valid model_relativeHlawka320Band1BoxCap560101 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560101) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560101_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560101_15_valid : leaf_relativeHlawka320Band1BoxCap560101_15.Valid model_relativeHlawka320Band1BoxCap560101 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560101) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560101_15 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560101 : tree_relativeHlawka320Band1BoxCap560101.Valid model_relativeHlawka320Band1BoxCap560101 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560101_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560101_1_valid,⟨leaf_relativeHlawka320Band1BoxCap560101_2_valid,leaf_relativeHlawka320Band1BoxCap560101_3_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560101_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560101_5_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560101_6_valid,leaf_relativeHlawka320Band1BoxCap560101_7_valid⟩,leaf_relativeHlawka320Band1BoxCap560101_8_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560101_9_valid,leaf_relativeHlawka320Band1BoxCap560101_10_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560101_11_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560101_12_valid,leaf_relativeHlawka320Band1BoxCap560101_13_valid⟩,leaf_relativeHlawka320Band1BoxCap560101_14_valid⟩,leaf_relativeHlawka320Band1BoxCap560101_15_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560101 (p : ℝ) (hpa : (2081/640 : ℝ)≤p) (hpb : p≤(1041/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3196452247/2705300000 : ℝ) (3062994999/1352650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560101.orders model_relativeHlawka320Band1BoxCap560101.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560101,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560101.orders model_relativeHlawka320Band1BoxCap560101.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560101.orders model_relativeHlawka320Band1BoxCap560101.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560101.caps j).Valid (2081/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560100_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_9_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560101.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560101.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560101,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560101.signs i (model_relativeHlawka320Band1BoxCap560101.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560101 p (2081/640 : ℝ) (1041/320:ℚ) (1041/721:ℚ) supportGridRelative1041d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1041d320n128,support_relativeHlawka320Band1BoxCap560101,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560101 valid_relativeHlawka320Band1BoxCap560101
private def model_relativeHlawka320Band1BoxCap560102 : ChartReplay 128 70 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1041d320n128 (by decide) (1041/721:ℚ) 959194813945469311559462565280069042298237941327516382721775115230972984290709029732543043003524652057895574527252509986248978765821611733591476867313987285806022587543756363444441805416533363415104533090111466216354251469381889250073040186754168440824988851106668413839804998759368710884073674482136965557124539148695044978765092708404003668777935118077514067399568850390798409910355884247576654936229030936506135726617940151960555364325083811998717727286862543898083740246727291377051000605247226254550432425934077698949535708621157228984797231082892638286009381160673019401894994466361802185031515129005489544858496447126585681896828932775495262454514434079621563412332335563762378253757690691564516394313004993492361474400831457047310938786589164230845179086660762115418799809817446147013899020893497008208271188474955274203675293374329741155122665521703557367484595614473877746931407744341117535712155849735019836006532927015212128011787623249157864287570570626557941964891525341005748356510740035906391909579194311151153351155154105650726318986635425377063614926731797708352530393222591979910239922090021396207901629632020804229095288778276915245996251359357735537006453998350390103635493006061969691482818944374828877181187843383445981027927919615035924992299751495153083144292228159758213793565962081265744193501767830662784306997197964270882874750382077493549485136241199922350357128240830847834890227578673533294809084251500769630425022570455175321384073882429349399640651496582974580283026647805325218663298812986893576838387193198704985638363992240987103746305346811110846483897740836282673892938683361397233156571629782781309246210126170241304303594353496920923958715674508405425181615963068760760340387036306435566175260445363734160283969664009030342655887561327991455224391739471324481041634040172 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560100_0,cap_relativeHlawka320Band1BoxCap560100_1,cap_relativeHlawka320Band1BoxCap560100_2,cap_relativeHlawka320Band1BoxCap560100_5,cap_relativeHlawka320Band1BoxCap560100_3,cap_relativeHlawka320Band1BoxCap560100_6,cap_relativeHlawka320Band1BoxCap560100_4,cap_relativeHlawka320Band1BoxCap560100_9,cap_relativeHlawka320Band1BoxCap560100_8,cap_relativeHlawka320Band1BoxCap560100_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560102_0 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3550303540018185205034138756850153394658469284569133445984645919060875478745486256997077589608920278562836142896516075801201711126912052650335468053569961132461051458507878221352512996835554084315865218790596875142997624547274633892791641703432321 (-27655761746170552967470287/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560102_1 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3550195862003866748380011682794858517835265885104359290036147745588652165609468986327130245988013552870165558714339555148518084302034264147694674089655568265242529744354735620121413698488561143313912967313014290457037506001940993055172262958407938 (-1106196917227323733731/270530000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560102_2 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3550423616371839768900349457537374208356353593257076909200878951043868084276387521510540660996870561896369344403721045433450226372898544185807228065044616742245235638835795450864960075949038368324474310839431763378177640806553248725703656602280194 (-27656697382159008498154713/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560102_3 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3545049613489840737416334375408126774190602254069865151683092797170272244283826168173148387851996106053036941460340198930586389426510989710317587340260436356279643737081260522639125641440016257038415387446978894873600124339611073441795621990899969 (-27614835152804946162754713/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560102_4 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3550280175920739298975322777753548388580416201830345552509470605171833706765751544624662514593434243871215362972242250710427627293759235976410783789832817301053751138274659277560185740496140706110110128439326074332283847701021506822750645482365185 (-27655579743344342749173081/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560102_5 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3549050734712745835638533849123801949679485788390943486141341584379759756742624292324272106298650230127747636385756296717333690095313020892975895829786709027514711094658180115254526536135753869274425161373308540221484685677680569005470602385334402 (-27646002504358699281679713/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560102_6 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3549784242347294038855581689878421102603229302593440981844454790198103418706312200463330311500596175808486206990371225279601175531007675070362542404666619796889005075386669468713429451945399593952984388819480604865953088421740621438176688139346181 (-13825858239166333454876397/3381625000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560102_7 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3549481811427058920620574913969940866969115437825460342517544649927369342312864116320821891256014194830958688576165368379751656230471808755924336060780481219161325246428384664580519509162907468229312367774103200725630718538492631447053633098166400 (-3456170067876603450613329/845406250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560102_8 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3543880392787194384799136979107401186368042185139901053386954721018226488727498094146598726131101552956419566434837067691826439186677464756705997196983752638186154375985281457421810809179763531247862499615967753331868313496864049869785395929514112 (-27605727191013159347373081/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560102_9 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3548845979785179222310008093871382020839179909265353004426703873050582708668972392583464007722451972580261722579193253186276083329959612963289634529057449995110448951705064164143158725802461514645805579029682203277296666245878081109941616343990400 (-13822203928204422788860581/3381625000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560102_10 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3547843042692452967556110826236902126514380929102726542883374641211717474426743392243084487347170148377808474212518639657606436421876388228221160797139483594632491984880083134454250755117078307131738533870120126379092215376633384966160933909876864 (-13818297834352252610614419/3381625000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560102_11 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3549282578448944666857614796337943364640437029438523062087446679311922132265117303495856157353391139483705635919822503772228256471579206491979783852291478588349270959885674653303128096642096207931310166393983992427091903322039806160300536732786952 (-27647808941334492154451919/6763250000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560102 : ChartTree 70 10 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560102_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560102_1)
                  (.leaf leaf_relativeHlawka320Band1BoxCap560102_2)))
              (.leaf leaf_relativeHlawka320Band1BoxCap560102_3))
            (.leaf leaf_relativeHlawka320Band1BoxCap560102_4))
          (.leaf leaf_relativeHlawka320Band1BoxCap560102_5))
        (.leaf leaf_relativeHlawka320Band1BoxCap560102_6))
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560102_7)
            (.leaf leaf_relativeHlawka320Band1BoxCap560102_8))
          (.leaf leaf_relativeHlawka320Band1BoxCap560102_9))
        (.leaf leaf_relativeHlawka320Band1BoxCap560102_10)))
    (.leaf leaf_relativeHlawka320Band1BoxCap560102_11)

private def supportIndex_relativeHlawka320Band1BoxCap560102 {n : ℕ} (start : ℕ) (h : start+n≤70)
    (j : Fin n) : Fin 70 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560102_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560102.support (supportIndex_relativeHlawka320Band1BoxCap560102 0 (by decide) j)).witness).Valid supportGridRelative1041d320n128 (1041/721:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560102_through70 : ∀ j : Fin 6, ((model_relativeHlawka320Band1BoxCap560102.support (supportIndex_relativeHlawka320Band1BoxCap560102 64 (by decide) j)).witness).Valid supportGridRelative1041d320n128 (1041/721:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560102 : ∀ j, ((model_relativeHlawka320Band1BoxCap560102.support j).witness).Valid supportGridRelative1041d320n128 (1041/721:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560102 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560102_through64 a
    rwa [hEq] at hValid
  by_cases ht70 : j.val<70
  · let a : Fin 6 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560102 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560102_through70 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560102_0_valid : leaf_relativeHlawka320Band1BoxCap560102_0.Valid model_relativeHlawka320Band1BoxCap560102 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560102) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560102_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560102_1_valid : leaf_relativeHlawka320Band1BoxCap560102_1.Valid model_relativeHlawka320Band1BoxCap560102 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560102) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560102_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560102_2_valid : leaf_relativeHlawka320Band1BoxCap560102_2.Valid model_relativeHlawka320Band1BoxCap560102 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560102) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560102_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560102_3_valid : leaf_relativeHlawka320Band1BoxCap560102_3.Valid model_relativeHlawka320Band1BoxCap560102 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560102) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560102_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560102_4_valid : leaf_relativeHlawka320Band1BoxCap560102_4.Valid model_relativeHlawka320Band1BoxCap560102 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560102) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560102_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560102_5_valid : leaf_relativeHlawka320Band1BoxCap560102_5.Valid model_relativeHlawka320Band1BoxCap560102 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560102) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560102_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560102_6_valid : leaf_relativeHlawka320Band1BoxCap560102_6.Valid model_relativeHlawka320Band1BoxCap560102 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560102) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560102_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560102_7_valid : leaf_relativeHlawka320Band1BoxCap560102_7.Valid model_relativeHlawka320Band1BoxCap560102 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560102) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560102_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560102_8_valid : leaf_relativeHlawka320Band1BoxCap560102_8.Valid model_relativeHlawka320Band1BoxCap560102 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560102) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560102_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560102_9_valid : leaf_relativeHlawka320Band1BoxCap560102_9.Valid model_relativeHlawka320Band1BoxCap560102 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560102) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560102_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560102_10_valid : leaf_relativeHlawka320Band1BoxCap560102_10.Valid model_relativeHlawka320Band1BoxCap560102 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560102) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560102_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560102_11_valid : leaf_relativeHlawka320Band1BoxCap560102_11.Valid model_relativeHlawka320Band1BoxCap560102 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560102) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560102_11 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560102 : tree_relativeHlawka320Band1BoxCap560102.Valid model_relativeHlawka320Band1BoxCap560102 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560102_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560102_1_valid,leaf_relativeHlawka320Band1BoxCap560102_2_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560102_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560102_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560102_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560102_6_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560102_7_valid,leaf_relativeHlawka320Band1BoxCap560102_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560102_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560102_10_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560102_11_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560102 (p : ℝ) (hpa : (2081/640 : ℝ)≤p) (hpb : p≤(1041/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3196452247/2705300000 : ℝ) (3062994999/1352650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560102.orders model_relativeHlawka320Band1BoxCap560102.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560102,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560102.orders model_relativeHlawka320Band1BoxCap560102.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560102.orders model_relativeHlawka320Band1BoxCap560102.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560102.caps j).Valid (2081/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560100_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_9_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560100_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560102.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560102.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560102,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560102.signs i (model_relativeHlawka320Band1BoxCap560102.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560102 p (2081/640 : ℝ) (1041/320:ℚ) (1041/721:ℚ) supportGridRelative1041d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1041d320n128,support_relativeHlawka320Band1BoxCap560102,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560102 valid_relativeHlawka320Band1BoxCap560102
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (2081/640 : ℝ)≤p) (hb : p≤(1041/320 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (3196452247/2705300000 : ℝ) (3062994999/1352650000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560100 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560101 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560102 p ha hb X h he ht

#print axioms solution
