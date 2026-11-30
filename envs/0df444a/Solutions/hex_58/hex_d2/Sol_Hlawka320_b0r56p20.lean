-- Prove2me | solution 1 for Hlawka320.b0r56p20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:27:12.84487+00:00
-- url     : https://prove2.me/submissions/43bd4bfb-dd75-46ea-8547-ea79f8cc05f5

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

def gridExponentsRelative513d160n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113736498933, 10113736498936), (10227873331420, 10227873331423), (10342408810800, 10342408810803),
  (10457341270365, 10457341270368), (10572669062970, 10572669062973), (10688390560660, 10688390560663), (10804504154302, 10804504154305),
  (10921008253234, 10921008253237), (11037901284912, 11037901284915), (11155181694578, 11155181694581), (11272847944929, 11272847944932),
  (11390898515796, 11390898515799), (11509331903835, 11509331903838), (11628146622218, 11628146622221), (11747341200340, 11747341200343),
  (11866914183528, 11866914183531), (11986864132758, 11986864132761), (12107189624383, 12107189624386), (12227889249860, 12227889249863),
  (12348961615491, 12348961615494), (12470405342166, 12470405342169), (12592219065114, 12592219065117), (12714401433658, 12714401433661),
  (12836951110977, 12836951110980), (12959866773875, 12959866773878), (13083147112552, 13083147112555), (13206790830384, 13206790830387),
  (13330796643705, 13330796643708), (13455163281595, 13455163281598), (13579889485673, 13579889485676), (13704974009896, 13704974009899),
  (13830415620358, 13830415620361), (13956213095102, 13956213095105), (14082365223923, 14082365223926), (14208870808190, 14208870808193),
  (14335728660662, 14335728660665), (14462937605309, 14462937605312), (14590496477143, 14590496477146), (14718404122045, 14718404122048),
  (14846659396601, 14846659396604), (14975261167936, 14975261167939), (15104208313561, 15104208313564), (15233499721212, 15233499721215),
  (15363134288699, 15363134288702), (15493110923758, 15493110923761), (15623428543902, 15623428543905), (15754086076281, 15754086076284),
  (15885082457539, 15885082457542), (16016416633677, 16016416633680), (16148087559919, 16148087559922), (16280094200579, 16280094200582),
  (16412435528933, 16412435528936), (16545110527090, 16545110527093), (16678118185868, 16678118185871), (16811457504674, 16811457504677),
  (16945127491380, 16945127491383), (17079127162212, 17079127162215), (17213455541628, 17213455541631), (17348111662211, 17348111662214),
  (17483094564554, 17483094564557), (17618403297155, 17618403297158), (17754036916305, 17754036916308), (17889994485991, 17889994485994),
  (18026275077785, 18026275077788), (18162877770751, 18162877770754), (18299801651339, 18299801651342), (18437045813294, 18437045813297),
  (18574609357556, 18574609357559), (18712491392170, 18712491392173), (18850691032190, 18850691032193), (18989207399593, 18989207399596),
  (19128039623188, 19128039623191), (19267186838528, 19267186838531), (19406648187829, 19406648187832), (19546422819878, 19546422819881),
  (19686509889959, 19686509889962), (19826908559766, 19826908559769), (19967617997325, 19967617997328), (20108637376917, 20108637376920),
  (20249965878999, 20249965879002), (20391602690129, 20391602690132), (20533547002891, 20533547002894), (20675798015825, 20675798015828),
  (20818354933349, 20818354933352), (20961216965695, 20961216965698), (21104383328835, 21104383328838), (21247853244412, 21247853244415),
  (21391625939677, 21391625939680), (21535700647420, 21535700647423), (21680076605905, 21680076605908), (21824753058806, 21824753058809),
  (21969729255145, 21969729255148), (22115004449229, 22115004449232), (22260577900588, 22260577900591), (22406448873920, 22406448873923),
  (22552616639025, 22552616639028), (22699080470751, 22699080470754), (22845839648938, 22845839648941), (22992893458356, 22992893458359),
  (23140241188658, 23140241188661), (23287882134317, 23287882134320), (23435815594578, 23435815594581), (23584040873402, 23584040873405),
  (23732557279417, 23732557279420), (23881364125864, 23881364125867), (24030460730547, 24030460730550), (24179846415784, 24179846415787),
  (24329520508359, 24329520508362), (24479482339470, 24479482339473), (24629731244685, 24629731244688), (24780266563897, 24780266563900),
  (24931087641271, 24931087641274), (25082193825205, 25082193825208), (25233584468283, 25233584468286), (25385258927230, 25385258927233),
  (25537216562871, 25537216562874), (25689456740083, 25689456740086), (25841978827761, 25841978827764), (25994782198769, 25994782198772),
  (26147866229902, 26147866229905), (26301230301847, 26301230301850), (26454873799140, 26454873799143), (26608796110129, 26608796110132),
  (26762996626934, 26762996626937), (26917474745411, 26917474745414), (27072229865111, 27072229865114), (27227261389246, 27227261389249),
  (27382568724651, 27382568724654)
]

def supportGridRelative513d160n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative513d160n128[i.val]!⟩

theorem supportGridValidRelative513d160n128 : supportGridRelative513d160n128.Valid (513/353:ℚ) (513/353:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2051/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2414644122571/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1674425095953/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12414644122571/10000000000000 : ℝ) ^ (2051/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12414644122571/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(2051/640:ℚ)) ⟨12414644122571, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3522267304631/2500000000000 : ℝ) ^ (2051/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3522267304631/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(2051/640:ℚ)) ⟨3522267304631, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2051/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119436451/102550000:ℚ),(295623189/128187500:ℚ),(709413/1000000:ℚ),(2414644122571/10000000000000:ℚ),(1674425095953/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560200_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001911/5000000000000:ℚ),(69101/100000000:ℚ),(159207/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560200_0_valid : cap_relativeHlawka320Band0BoxCap560200_0.Valid (2051/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560200_0) (p:=(2051/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(63804133/50000000000:ℚ)⟩,⟨(1384113623/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1384113623/10000000000000:ℚ),(63804133/50000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560200_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001911/5000000000000:ℚ),(159207/50000000:ℚ),(159207/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560200_1_valid : cap_relativeHlawka320Band0BoxCap560200_1.Valid (2051/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560200_1) (p:=(2051/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(63804133/50000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(63804133/50000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560200_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998441795661/5000000000000:ℚ),(567727/100000000:ℚ),(19899/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560200_2_valid : cap_relativeHlawka320Band0BoxCap560200_2.Valid (2051/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560200_2) (p:=(2051/640:ℚ)) (caps:=![⟨(1384113623/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1384113623/10000000000000:ℚ),(63804133/50000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(63804133/50000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560200_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4998441795661/5000000000000:ℚ),(567727/100000000:ℚ),(13819/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560200_3_valid : cap_relativeHlawka320Band0BoxCap560200_3.Valid (2051/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560200_3) (p:=(2051/640:ℚ)) (caps:=![⟨(1384113623/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1384113623/10000000000000:ℚ),(1384113623/10000000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(1384113623/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560200_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2498441953409/2500000000000:ℚ),(567673/100000000:ℚ),(567673/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560200_4_valid : cap_relativeHlawka320Band0BoxCap560200_4.Valid (2051/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560200_4) (p:=(2051/640:ℚ)) (caps:=![⟨(1384113623/10000000000000:ℚ),(1384113623/10000000000000:ℚ)⟩,⟨(1384113623/10000000000000:ℚ),(63804133/50000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(1384113623/10000000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(63804133/50000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560200_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9971396621033/10000000000000:ℚ),(63627/20000000:ℚ),(521337/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560200_5_valid : cap_relativeHlawka320Band0BoxCap560200_5.Valid (2051/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560200_5) (p:=(2051/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(63804133/50000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(117648358371/10000000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(63804133/50000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(117648358371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560200_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001911/5000000000000:ℚ),(159207/50000000:ℚ),(29251/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560200_6_valid : cap_relativeHlawka320Band0BoxCap560200_6.Valid (2051/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560200_6) (p:=(2051/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(117648358371/10000000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(117648358371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560200_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9971396621033/10000000000000:ℚ),(521337/20000000:ℚ),(63627/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560200_7_valid : cap_relativeHlawka320Band0BoxCap560200_7.Valid (2051/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560200_7) (p:=(2051/640:ℚ)) (caps:=![⟨(63804133/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(63804133/50000000000:ℚ)⟩,⟨(117648358371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(117648358371/10000000000000:ℚ),(63804133/50000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560200_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001911/5000000000000:ℚ),(29251/2000000:ℚ),(159207/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560200_8_valid : cap_relativeHlawka320Band0BoxCap560200_8.Valid (2051/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560200_8) (p:=(2051/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(63804133/50000000000:ℚ)⟩,⟨(117648358371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(117648358371/10000000000000:ℚ),(63804133/50000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560200_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9971396621033/10000000000000:ℚ),(521337/20000000:ℚ),(58451/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560200_9_valid : cap_relativeHlawka320Band0BoxCap560200_9.Valid (2051/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560200_9) (p:=(2051/640:ℚ)) (caps:=![⟨(63804133/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(117648358371/10000000000000:ℚ)⟩,⟨(117648358371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(117648358371/10000000000000:ℚ),(117648358371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560200_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(29251/2000000:ℚ),(29251/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560200_10_valid : cap_relativeHlawka320Band0BoxCap560200_10.Valid (2051/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560200_10) (p:=(2051/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(117648358371/10000000000000:ℚ)⟩,⟨(117648358371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(117648358371/10000000000000:ℚ),(117648358371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560200_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9971396621033/10000000000000:ℚ),(58451/4000000:ℚ),(521337/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560200_11_valid : cap_relativeHlawka320Band0BoxCap560200_11.Valid (2051/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560200_11) (p:=(2051/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(63804133/50000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(117648358371/10000000000000:ℚ)⟩,⟨(117648358371/10000000000000:ℚ),(63804133/50000000000:ℚ)⟩,⟨(117648358371/10000000000000:ℚ),(117648358371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560200 : ChartReplay 128 100 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative513d160n128 (by decide) (513/353:ℚ) 187375222550435489870256197127701514632361642805913987855461526504767695350330696271311055545628637352692586191510867588435646808099956004647449190477486726041332121342599323364624438970347186758026768131483770455207887592431007805651877082969334351453146182491510773031419244857470288365845905328121179940699026425989793721599081382645647383671793766450637436991565260864409197399111875712377537286331036261942933681403779158832812801744246880292539596811895745437334267911566844058228829133145186681196531430515454805797610568708625202667211284463167476296574600517786553091154304280556305938072147200544434309569196433901340507467462155736748090715261466175837299076530072723100406050931584494336665483602029650885499270670281498982336610553767547293497487240442380442753740492048343210446052645869199137367486788452021068306963142156745555338087293063550647355443156224769887420945840117883033855401554376598336403864540835570516016767200932260241609446320788639949134452844291328651877422489837637371299839328722594478500714942748322905598983635186496085139234490631695532197110845185577578158614890674277039447256124305603314128062039774024687470248385845644604181354028121906699088686960009625900739750827788290772200514088060419907842929385446683280823212665091488491005006313303473897971225287954256030297334580295849817833834010784058583312551768713052401937937095047029066368394442767707338472227089320840530931119286566085353691662332810077768456270778985829630028905952034865738898657505118489716991934721980994564343094911377165859636231805532200258168297118253308611010686503182093786948174930317582801196248093382635050881465027971733502863698068013454779918699547437426785495220640764783477696813418109648659955354475249995161167121933868374703096772646875484906508773516139396743441037946590524642745238812058937805336677963258200042194319499174318406888071940951446434828799520372418237171278930661131804716056215460226983889115508403791845636981558378102591535590345863585987687178304795874012152960495446707671707977637829865776275445349734031845912327987879349828860379327775890704211818310935123740248846927392352963015630360655704368014824194977373258426711425981155660375623656489163242068486260379684212422777003946293958876424599645990922796833160250230869223909265236572132174324114200746417378422094194213775104797777821496482342752491760630341121443393815041263232216949396378291239943534432882077699202436095141112776706233023738572206250797703533378667116029513126015613611337740467561943736235104403472696130226910771385920876628765945332867925379555157027 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560200_0,cap_relativeHlawka320Band0BoxCap560200_1,cap_relativeHlawka320Band0BoxCap560200_2,cap_relativeHlawka320Band0BoxCap560200_3,cap_relativeHlawka320Band0BoxCap560200_4,cap_relativeHlawka320Band0BoxCap560200_5,cap_relativeHlawka320Band0BoxCap560200_6,cap_relativeHlawka320Band0BoxCap560200_7,cap_relativeHlawka320Band0BoxCap560200_8,cap_relativeHlawka320Band0BoxCap560200_9,cap_relativeHlawka320Band0BoxCap560200_10,cap_relativeHlawka320Band0BoxCap560200_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560200_0 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3462379987301899024934091954181435025082377242324235803338105691855511582800166178338626778386282142256121552049447937356983789321119445737597090501601858205574424859260862209578404275874207582899938375660539498001516882589850140544414805799030913 (-511193245468918881742341/128187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_1 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3462417859540123145881456234512483746688505776967657594194800979821693521881816591963633182421763402217188339953642808910195278767028963989816776063472665618138301191329003395593509116051749905909414558162226960722195769265386176150635928023281793 (-81791813088922015521/20510000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_2 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3462458596940798697576769894054373897135440145482206115238497290904958973012859898755844200942761552948104009091567704112760606114612561147980328183880408385855660506915410444036037286433444835193541000395011382739164221209338351332695695420793090 (-5112048514798472391/1281875000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_3 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3462210083168516997455630041766919990427831302956990050786969421247771664725798691185151680565359634240961548526172482797212978027558505544106319327829897822796749890550341874887425539203132534918952949957720741486969960671929921888488304822775939 (-511168163424970368382659/128187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_4 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3462417546976946540543507729935604078427058812958207878417422154539027974746095219096843140674430709184878577077686488709462934986266566601732751093357783955191744083369635101153962849962050777539723184467715866353241069644586423195948923942838532 (-511198794262896858894579/128187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_5 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3462290516092613507738463260770817062764751164365165300424836356993341923307634634436941068358267498429100048944509340054299137974390239349767294147185750228209231949058236701267814962087033828474379061358587805809923325315156581187890027283505283 (-63897505289762873358027/16023437500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_6 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3462426611309066019959451792915935456783471083818042132216521462693947318414620981843248001841902362662702729119962469470881817577971876818671998787590586945076974500183150595179845552757995344044401712140047783713713505320567897217455690194854148 (-63900015415301693610723/16023437500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_7 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3462293433348927743006590869010836805228063774214786603728562825439622356998992698624305199741279980586009598088230027422426198882126090869943352173549058193776651471263596211959994834779814954326426832963206940873931796701768674059883331779350659 (-1022360938855830422114523/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_8 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3462205264486212464953448599929549320395049585434278231433632758456234496670984376239949503239797139187080370040731435312739137143842823338153091579830428667416748619801598672229299286245340380788729359912495163145118779606936761159826934005735684 (-1022334907735873869746817/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_9 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3462291896579976774369592608207614505509090698355974441951705179462518593530144443723325984497509580702411287886479657555309510606703367068081398626183458723544092675118390136365984952738645898324414228919270990043496633905596962570196387597099268 (-1022360484113902929453183/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_10 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3455149619620558558565182896529134193289880545009221057989252773329479958822061768853415581200451953002410561233761222441602003003322006709277554488234049392642994258172090361829392716062328903638107336569794799938702639905823299032068867690569985 (-2040502976271512402178147/512750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_11 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3457141636838518138856416907080142208893411903539994362806688304302527647196843351509991238186129683104349570909873149917260417544524235258046596862010316822078296555080646712715827412968331582308640300767773034093786133845755159668366520132018433 (-2041679380752388696246161/512750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_12 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3461908824360193961631417041885288859031207394735049348156478040694704723173337118719932332789103856108754805959897567978421962467910651979522552174429804476373008330174453753765604141466000626377069356318102815898920768318202418786543116598804608 (-408898950886885661661951/102550000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_13 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3453936822401715257878003978958508217910025543181470799949333315340304295692525899734109373637603638095472631776268062810603338664074975134659272459398831880784784739873562040802820735937509998820556564324265874177603682361535107282562659399991424 (-2039786702754628860309609/512750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_14 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3461417839703710524823960651407014665449664062008866011242565132713889606228037356981321287623814940735038179204805960377876451716128748686962880033612218047650730074309011246351877367641019770916205681689077699243549294792000673137696231615078664 (-2044204760847066973340391/512750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_15 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3462012803710256751423529051208495360254679004371358077249951462875828387287312025173008988483195056239950018326759752428402922369460500129421924396669453269888113890505470517363370598012331431961774169536722886259724270426772861372617739541651720 (-2044556117669988539449437/512750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_16 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3461490823205433275881523286506879740730916956739162319024604543074883356626341362781888712941768200871300491029324796113648409414428260592744822586192803441257512857780290984163102348282009223299243248170372688802913743060556806767539868855718018 (-2044247886893182689687573/512750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_17 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3453943542510011144389008491018895082661139840616411697645731600970782741629306805518616011639123530418347660190610603190829484140057741615556146396607103052121963107796700380472698823626236590059291284794617209002504886849321566055341768116633730 (-40795813613062575729/10255000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_18 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3457271246369057291632669105521590321057875594201530550998878084042165372767466695558036963469293117410670084429791965390251714228204088296114134556325962811294074230968536107044457733355014738585859742443441860972972164184560999035974568164483202 (-10208779501968125961/2563750000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560200_19 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3458220214219968172478021809973178215302452018816494948570977562607092259229448397747660674550341076507727830845679803221149117818619320689607271140136686545021245501180812765278687987031647784169720479223444974613060363100241325481498992552329346 (-40846326948285925749/10255000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560200 : ChartTree 100 12 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 1 true
            (.split 2 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560200_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560200_1))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560200_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560200_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560200_4)))
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560200_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560200_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560200_7)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560200_8)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560200_9))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560200_10))
            (.leaf leaf_relativeHlawka320Band0BoxCap560200_11))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560200_12)
            (.leaf leaf_relativeHlawka320Band0BoxCap560200_13)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560200_14))
      (.leaf leaf_relativeHlawka320Band0BoxCap560200_15))
    (.split 2 false
      (.split 1 false
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560200_16)
          (.leaf leaf_relativeHlawka320Band0BoxCap560200_17))
        (.leaf leaf_relativeHlawka320Band0BoxCap560200_18))
      (.leaf leaf_relativeHlawka320Band0BoxCap560200_19))

private def supportIndex_relativeHlawka320Band0BoxCap560200 {n : ℕ} (start : ℕ) (h : start+n≤100)
    (j : Fin n) : Fin 100 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560200_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560200.support (supportIndex_relativeHlawka320Band0BoxCap560200 0 (by decide) j)).witness).Valid supportGridRelative513d160n128 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560200_through100 : ∀ j : Fin 36, ((model_relativeHlawka320Band0BoxCap560200.support (supportIndex_relativeHlawka320Band0BoxCap560200 64 (by decide) j)).witness).Valid supportGridRelative513d160n128 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560200 : ∀ j, ((model_relativeHlawka320Band0BoxCap560200.support j).witness).Valid supportGridRelative513d160n128 (513/353:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560200 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560200_through64 a
    rwa [hEq] at hValid
  by_cases ht100 : j.val<100
  · let a : Fin 36 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560200 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560200_through100 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560200_0_valid : leaf_relativeHlawka320Band0BoxCap560200_0.Valid model_relativeHlawka320Band0BoxCap560200 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560200_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_1_valid : leaf_relativeHlawka320Band0BoxCap560200_1.Valid model_relativeHlawka320Band0BoxCap560200 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560200_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_2_valid : leaf_relativeHlawka320Band0BoxCap560200_2.Valid model_relativeHlawka320Band0BoxCap560200 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560200_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_3_valid : leaf_relativeHlawka320Band0BoxCap560200_3.Valid model_relativeHlawka320Band0BoxCap560200 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560200_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_4_valid : leaf_relativeHlawka320Band0BoxCap560200_4.Valid model_relativeHlawka320Band0BoxCap560200 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560200_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_5_valid : leaf_relativeHlawka320Band0BoxCap560200_5.Valid model_relativeHlawka320Band0BoxCap560200 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560200_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_6_valid : leaf_relativeHlawka320Band0BoxCap560200_6.Valid model_relativeHlawka320Band0BoxCap560200 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560200_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_7_valid : leaf_relativeHlawka320Band0BoxCap560200_7.Valid model_relativeHlawka320Band0BoxCap560200 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560200_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_8_valid : leaf_relativeHlawka320Band0BoxCap560200_8.Valid model_relativeHlawka320Band0BoxCap560200 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560200_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_9_valid : leaf_relativeHlawka320Band0BoxCap560200_9.Valid model_relativeHlawka320Band0BoxCap560200 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560200_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_10_valid : leaf_relativeHlawka320Band0BoxCap560200_10.Valid model_relativeHlawka320Band0BoxCap560200 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560200_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_11_valid : leaf_relativeHlawka320Band0BoxCap560200_11.Valid model_relativeHlawka320Band0BoxCap560200 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560200_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_12_valid : leaf_relativeHlawka320Band0BoxCap560200_12.Valid model_relativeHlawka320Band0BoxCap560200 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560200_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_13_valid : leaf_relativeHlawka320Band0BoxCap560200_13.Valid model_relativeHlawka320Band0BoxCap560200 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560200_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_14_valid : leaf_relativeHlawka320Band0BoxCap560200_14.Valid model_relativeHlawka320Band0BoxCap560200 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560200_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_15_valid : leaf_relativeHlawka320Band0BoxCap560200_15.Valid model_relativeHlawka320Band0BoxCap560200 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560200_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_16_valid : leaf_relativeHlawka320Band0BoxCap560200_16.Valid model_relativeHlawka320Band0BoxCap560200 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560200_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_17_valid : leaf_relativeHlawka320Band0BoxCap560200_17.Valid model_relativeHlawka320Band0BoxCap560200 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560200_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_18_valid : leaf_relativeHlawka320Band0BoxCap560200_18.Valid model_relativeHlawka320Band0BoxCap560200 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560200_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560200_19_valid : leaf_relativeHlawka320Band0BoxCap560200_19.Valid model_relativeHlawka320Band0BoxCap560200 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560200) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560200_19 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560200 : tree_relativeHlawka320Band0BoxCap560200.Valid model_relativeHlawka320Band0BoxCap560200 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560200_0_valid,leaf_relativeHlawka320Band0BoxCap560200_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560200_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560200_3_valid,leaf_relativeHlawka320Band0BoxCap560200_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560200_5_valid,leaf_relativeHlawka320Band0BoxCap560200_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560200_7_valid,⟨leaf_relativeHlawka320Band0BoxCap560200_8_valid,leaf_relativeHlawka320Band0BoxCap560200_9_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560200_10_valid⟩,leaf_relativeHlawka320Band0BoxCap560200_11_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560200_12_valid,leaf_relativeHlawka320Band0BoxCap560200_13_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560200_14_valid⟩,leaf_relativeHlawka320Band0BoxCap560200_15_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560200_16_valid,leaf_relativeHlawka320Band0BoxCap560200_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560200_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560200_19_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560200 (p : ℝ) (hpa : (2051/640 : ℝ)≤p) (hpb : p≤(513/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119436451/102550000 : ℝ) (295623189/128187500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560200.orders model_relativeHlawka320Band0BoxCap560200.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560200,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560200.orders model_relativeHlawka320Band0BoxCap560200.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560200.orders model_relativeHlawka320Band0BoxCap560200.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560200.caps j).Valid (2051/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560200_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_11_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560200.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560200.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560200,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560200.signs i (model_relativeHlawka320Band0BoxCap560200.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560200 p (2051/640 : ℝ) (513/160:ℚ) (513/353:ℚ) supportGridRelative513d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative513d160n128,support_relativeHlawka320Band0BoxCap560200,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560200 valid_relativeHlawka320Band0BoxCap560200
private def cap_relativeHlawka320Band0BoxCap560201_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(5000000001911/5000000000000:ℚ),(159207/50000000:ℚ),(69101/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560201_3_valid : cap_relativeHlawka320Band0BoxCap560201_3.Valid (2051/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560201_3) (p:=(2051/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1384113623/10000000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(1384113623/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560201_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998441795661/5000000000000:ℚ),(19899/6250000:ℚ),(567727/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560201_5_valid : cap_relativeHlawka320Band0BoxCap560201_5.Valid (2051/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560201_5) (p:=(2051/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1384113623/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(63804133/50000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(1384113623/10000000000000:ℚ)⟩,⟨(63804133/50000000000:ℚ),(63804133/50000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560201 : ChartReplay 128 175 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative513d160n128 (by decide) (513/353:ℚ) 815367545226798580715689824614719366242644193028823656949087083306853650446176844874946242246026881436839550091918364331873272641231402847068389861828862599396905587855627857728723055718834794001639864778278844697118775394677703755135932263257805553349784020160368039106599320391818895653331224420037267756601394218237665445076731964824545718506316943208261095810942085683335627454452943501414387381937907312920873608933048699852096404565549544404500144675818542929307767830706283312466096776992751596649250862254236718928031182981615116495417556345587449097651652084790137876104746911565572418453550700454771773578306499095787555573234274285653769540655175693976025687233194465286008454645272756254783664703602483506246008294207332365824723266222849809801264137975140085424394303330345615015898176446169191017402392999183377170348178366083833299041675986851515828255260622701632425567158107268847626997515352744361881208606039903674690881615952826005650118699895460556914574042176767030723364244045842456504870147436849593522736329979819714868797168795748459409791469610527094592922047901591710455030762230513503135648017204492560921960831696884385451330632491282755532898700797384891327582044164228572226939009085810560114776611444207844656757524601313946430771652887722118793138759061097326344284923219722872846863567209244107784545300562515963427592687659178857057158675889356460625269848509910971248097591893747842249086884381701340964967262201161839146192287474277207886111745389015057038538295224006011893747914254137926691488420665841631700580176511558260310347212631964610712954217668392281338933831130291440648192464982860559191395402205363750982613782144826399436085437123173118249711261859083651712032369797873261396481486332921916200348933247921191794249723507329835723753809376627193584038533993273387711004657163392909750518046110778964396703410129496770547683891081011506327737721805452004237008916966365923946978260498424927148984102638082676675989860875492373878897580158684836302768799476754277399884813057338571707593971967666288795983013503244900715849320446549542993010777674124574326732956506184557107039731777037064492716958717982592911743137531385370895254042394339480220014755155760116470612204060628959664471188751572306577803484489352374401109519134795882839502411782064931121223467211638006721975808063037976764188692458446822792632011653003719192058209950803916650419872642290005254179320755909892453566664994391156610476648736469853851306316738205015963410241709162920516738542651668113644400583318528676635877314238398910562055349790952482876846171934051935081170734536002414886632227640851043842250567900155379765375419089072092972798461342113752201836719048904678088162738891139238732648458338905907703538376220796697468472723535069685745889653316885040315165265927278502601347343016555217265306552250133116182096280492858636056720339092073599198030402522546545223271790199247963377321481389618435695554763659089816850142775888178500320549209158637709870897438240336311250291694868711746476223500033947409964548009144308659428428386010334659439019146147511520330865902639635885619334931909187090396560999730501868052420445235264466995047892311688369984405338125249485043879840617169229028451137878062506880705577825162839292840901222708773080277432971207254450683207066836708957805081999186017619546400484329421413742705889891579871149356957567470693079652923554014181608520558292164239066367072090370079520871697008376860336818269022200365544029480391728037727285820763128556667990158664888057136986916555403270694470669441616511135986153341237575547964197904191961739960709287063169505360532438250391104273825709192023106850336198393797828320468322521974948063189663016922530477970929990691006504751904980679747605039429807978604260227198339112141624710177087156807519821220269664069548875401125816995473823006782027618028993472869696199838355118588060897746878620072544103276406103779468907429230613782620772312515230406011774499241829748890898056043771749597397179283457217911643189362658976555027114068053590899612155600985899743577408959941864875808467162239183468989872468883437255911019072652965714870500542842783194091214589800820089978326805515369773996013758074270487994318307763888796221499853081012037647207773268976393145869201456770172942188882833342383986404905466862001989545066986664373250126258446759404194224136422714524753421321015177230589531980421486860184153152134034350153961660353280897084927722462540742125815718479069226979371539459239979114211399793436013252817009652 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560200_0,cap_relativeHlawka320Band0BoxCap560200_1,cap_relativeHlawka320Band0BoxCap560200_2,cap_relativeHlawka320Band0BoxCap560201_3,cap_relativeHlawka320Band0BoxCap560200_3,cap_relativeHlawka320Band0BoxCap560201_5,cap_relativeHlawka320Band0BoxCap560200_4,cap_relativeHlawka320Band0BoxCap560200_5,cap_relativeHlawka320Band0BoxCap560200_7,cap_relativeHlawka320Band0BoxCap560200_8,cap_relativeHlawka320Band0BoxCap560200_9,cap_relativeHlawka320Band0BoxCap560200_10,cap_relativeHlawka320Band0BoxCap560200_11,cap_relativeHlawka320Band0BoxCap560200_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560201_0 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3462426663402928462476136691739339611780430842959087422714439349046299122328670702628433594299414394200548238987156331681176413864756617353116504848953084848960708268198139991680710200300741456918881187743256473166244752540211006692632112652095617 (-1022400263343804262136091/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_1 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3462384858078066367846068426980723307637515684226005621782437078529865452978162640269155141794706359898191994961003800160270749376116864779017612216230952344233888633870272021686092572233129225510286648063895456497621472522121527406655655814709377 (-1022387938962347692638909/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_2 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3462453127085209378052277121895860713597175572393447581807094006200932100534501537760712818152959887161216144681541529812029386485765383148386525963159105015730014707414792281752426339881211381940376419149954201687104262013375921342195366268883073 (-511204036552255183717341/128187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_3 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3462486154594196955142276400531643869020736839738349362735037956421040910846094589556053980396132015375111414586036990592012311800030804493121058965839038511626554911089862662281233066415954127810281054048930642764483362147337118866326804850254082 (-1022417839602882753536091/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_4 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3462287963493338266402293379873186269263278841010921755212523278645014557168032602697399189941590102835686494762809635580527415727378593915127913572802357031864304602239727386116512338169169419091520040532398435491902700103839612893162050772983939 (-1022359325285638638007659/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_5 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3462427601092458807654090237533039334307182952052972873775522729049299324336574847090896835397185297431098467128875840047487061090715636887473859473224098609438785131140898560077048551431919161904630760520185812444832151218682633864091770662920454 (-1022400539446420641176409/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_6 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3462341750406635479511248789121101682596747465197914659894888633744163158831186475399900283262438519031716397610226577070599860735723433142247246070059111560351318901183553808230940189857044320084843944581687119102607908200714123716830772830339203 (-63898449220032458808027/16023437500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_7 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3462499308294543378196902778882900179044979991571547527360676834505897959809140651481635755015927112327085282968988097326214318558339949284796986136278270132462964292200966994695081519245778798229369226915988783747143861673820268011546016499605766 (-1022421724811683856006499/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_8 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3462169788565674794530463745224761629357300082176754397062022764718927152389322299002057383801349927291183328431208416995074366091034585804065711974707110700540056017860032355669910107417180079054819172430196532636545628600109205672978904179933315 (-1022324424813733973879841/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_9 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3462308722897647414444367150350443765605555706896715825023970766452979331371238288864932352069206684960464091197216106675154647582292558785331862411942444996504183151771391258290468222161143664282992073699421597600695597497025595625113650186547331 (-1022365450374181730096817/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_10 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3462171585803939888546975855156296089482317096768481382621278849667080631487457755602259656505084185292248282940353571450235450671568161804221335062088199045115131478006938999874319243294141929656023149869180828844237546711294115698882133390409859 (-1022324942750362448783157/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_11 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3462318125839874613202864736164956135107688868328674497043582526013545114228793801888307395194989243556413288693006217635790183663749086302759693241698623320790372194329384683859985802746277390970739249631705976309529446549897471955697973610389766 (-1022368208314344561018501/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_12 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3462384493421027332935128888738803522960494123282104828851689328455896181111967162798477099598043313478141616559339861839189363059963787949933322502152790021882227305502631940693356862141664086893984975798847644407655048538813131749015138503991558 (-1022387823428562088684317/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_13 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3462327450641308669968465699975878542523774184288947650927661380872658403578460676842257551765323749737171216585425019102329235061581226473123509016337689861852379301111988614643611680396738268936786681907418863967741621680755098096471587167904006 (-511185502736783895072513/128187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_14 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3457463472722630136915978778830224026900158342736659143246282039985926744016101787811866372386414625142326656815876628925034437824004298551163053707710932909109745637055851070341776399484130770153781081562639361104162243662958733840770044498780417 (-2041869413716220560587573/512750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_15 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3461574954793785565836076791757355169970636050879534528553282924194324624690663776062468977835546341644204763719557757426305632298552708771724221945043948067832453249328868318771775615308569691679210149195152704506359273905482860807182367906570497 (-511074388242342489461091/128187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_16 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3457068080304305497372465798604808483725912502754460231890629461953208702495016154606977926337383156934580682504967375474552992790362067431072414022830514387130536654513302928275932949823635696788654317479621290532695340530190877022716907532820737 (-2041635955989795130437573/512750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_17 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3461770593295369064416110999397177637415932730738123053266014895613502623773084318789682831382854126120917053002849506988472609780702691375642059933925331409650009907148326480087615973090179770520589768524063133444836795073776199534831628943970432 (-2044413067512367099362573/512750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_18 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3460476842213801736215890471768769082178671140045756878259730896029292992470421085364153000033356472423791649815436116736308570472759454646641952957205965216302754842610406342898014839448832551438618555592206742587343676205037489334640718089683072 (-255456130367111227721541/64093750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_19 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3458963411312989200497728627322666990408621185386578755133303184280688608721552943616790466041314452306280160918820108434379978858034203532619164780346301721798120977587452330372906456999354287107781227978676862132327008559749555550071361969299720 (-2042755274122876686384609/512750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_20 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3461875171724853307401456270671802483197821467491825833309524301090991936229296845244870975145629489897788731834014059406807047426649728572163728226785493551456535031916147962118919406424519189844117340975982467632262531753134085860618866710257921 (-1022237437711838887436091/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_21 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3461634393891190647456629177534087040318657270927579821971290680750274639815044621150577360158840073548063788442848197778126829050910542808372378583918538181423596784209525687841566177513468027426526504536000116973411390016046588696799286369165576 (-2044332658937500423362573/512750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_22 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3459947620662054480345255452307708768287354859359106261320125550449928379070245652390388677662188080819490497290863124054252346906501086702324416724997566930255469951415459484047153532141369528660972545959176543478447951532572559283032232889393417 (-127708533604167196841613/32046875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_23 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3461747828277343964386217609119547553090766940641188774565597403661175957460733211987850084753911217635976672971739335015506713151186673143863377874392563060207471217262444687910641985438873789158891838520202331273383680664628862984469477049045122 (-1022199822155635440011091/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_24 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3460599497213663211262910853660978384810283088795213998792305726711032901701726171559022536732021229112868880689778667088006788011806415243001568513357680763019512615557076458224790626063862314368901468021326964393768973043347853580410721793659010 (-2043721493446966604709609/512750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_25 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3458033145158808170310390728644862002104713703630678521929287468683188292494763783609828285571633659602789426245948241015438085501672683807934258224379496536248694015847664906506494279002501126098523593981350720614166052724475815133625469233467522 (-1021102939888278001151409/256375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560201_26 : ReplayLeaf 175 14 := (decodeReplayLeaf 16 3457837636891882029133647714674647876954463678573774801345614237608085015028225006387882277505332654584593669262902982339193205484840867638777615886191752226690444729330038378340901500885093347673902009429047911738856871082079105041626870230671490 (-81683616288852579051/20510000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560201 : ChartTree 175 14 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560201_0)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560201_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560201_2)))
                (.split 2 false
                  (.split 1 true
                    (.leaf leaf_relativeHlawka320Band0BoxCap560201_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560201_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560201_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560201_6)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560201_7))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560201_8)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560201_9)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560201_10)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560201_11)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560201_12)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560201_13)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560201_14))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560201_15)
              (.leaf leaf_relativeHlawka320Band0BoxCap560201_16)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560201_17)
              (.leaf leaf_relativeHlawka320Band0BoxCap560201_18))
            (.leaf leaf_relativeHlawka320Band0BoxCap560201_19)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560201_20)
          (.leaf leaf_relativeHlawka320Band0BoxCap560201_21)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560201_22))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560201_23)
          (.leaf leaf_relativeHlawka320Band0BoxCap560201_24))
        (.leaf leaf_relativeHlawka320Band0BoxCap560201_25))
      (.leaf leaf_relativeHlawka320Band0BoxCap560201_26))

private def supportIndex_relativeHlawka320Band0BoxCap560201 {n : ℕ} (start : ℕ) (h : start+n≤175)
    (j : Fin n) : Fin 175 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560201_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560201.support (supportIndex_relativeHlawka320Band0BoxCap560201 0 (by decide) j)).witness).Valid supportGridRelative513d160n128 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560201_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560201.support (supportIndex_relativeHlawka320Band0BoxCap560201 64 (by decide) j)).witness).Valid supportGridRelative513d160n128 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560201_through175 : ∀ j : Fin 47, ((model_relativeHlawka320Band0BoxCap560201.support (supportIndex_relativeHlawka320Band0BoxCap560201 128 (by decide) j)).witness).Valid supportGridRelative513d160n128 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560201 : ∀ j, ((model_relativeHlawka320Band0BoxCap560201.support j).witness).Valid supportGridRelative513d160n128 (513/353:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560201 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560201_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560201 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560201_through128 a
    rwa [hEq] at hValid
  by_cases ht175 : j.val<175
  · let a : Fin 47 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560201 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560201_through175 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560201_0_valid : leaf_relativeHlawka320Band0BoxCap560201_0.Valid model_relativeHlawka320Band0BoxCap560201 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560201_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_1_valid : leaf_relativeHlawka320Band0BoxCap560201_1.Valid model_relativeHlawka320Band0BoxCap560201 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560201_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_2_valid : leaf_relativeHlawka320Band0BoxCap560201_2.Valid model_relativeHlawka320Band0BoxCap560201 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560201_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_3_valid : leaf_relativeHlawka320Band0BoxCap560201_3.Valid model_relativeHlawka320Band0BoxCap560201 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560201_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_4_valid : leaf_relativeHlawka320Band0BoxCap560201_4.Valid model_relativeHlawka320Band0BoxCap560201 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560201_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_5_valid : leaf_relativeHlawka320Band0BoxCap560201_5.Valid model_relativeHlawka320Band0BoxCap560201 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560201_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_6_valid : leaf_relativeHlawka320Band0BoxCap560201_6.Valid model_relativeHlawka320Band0BoxCap560201 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560201_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_7_valid : leaf_relativeHlawka320Band0BoxCap560201_7.Valid model_relativeHlawka320Band0BoxCap560201 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560201_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_8_valid : leaf_relativeHlawka320Band0BoxCap560201_8.Valid model_relativeHlawka320Band0BoxCap560201 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560201_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_9_valid : leaf_relativeHlawka320Band0BoxCap560201_9.Valid model_relativeHlawka320Band0BoxCap560201 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560201_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_10_valid : leaf_relativeHlawka320Band0BoxCap560201_10.Valid model_relativeHlawka320Band0BoxCap560201 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560201_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_11_valid : leaf_relativeHlawka320Band0BoxCap560201_11.Valid model_relativeHlawka320Band0BoxCap560201 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560201_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_12_valid : leaf_relativeHlawka320Band0BoxCap560201_12.Valid model_relativeHlawka320Band0BoxCap560201 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560201_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_13_valid : leaf_relativeHlawka320Band0BoxCap560201_13.Valid model_relativeHlawka320Band0BoxCap560201 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560201_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_14_valid : leaf_relativeHlawka320Band0BoxCap560201_14.Valid model_relativeHlawka320Band0BoxCap560201 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560201_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_15_valid : leaf_relativeHlawka320Band0BoxCap560201_15.Valid model_relativeHlawka320Band0BoxCap560201 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560201_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_16_valid : leaf_relativeHlawka320Band0BoxCap560201_16.Valid model_relativeHlawka320Band0BoxCap560201 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560201_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_17_valid : leaf_relativeHlawka320Band0BoxCap560201_17.Valid model_relativeHlawka320Band0BoxCap560201 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560201_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_18_valid : leaf_relativeHlawka320Band0BoxCap560201_18.Valid model_relativeHlawka320Band0BoxCap560201 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560201_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_19_valid : leaf_relativeHlawka320Band0BoxCap560201_19.Valid model_relativeHlawka320Band0BoxCap560201 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560201_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_20_valid : leaf_relativeHlawka320Band0BoxCap560201_20.Valid model_relativeHlawka320Band0BoxCap560201 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560201_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_21_valid : leaf_relativeHlawka320Band0BoxCap560201_21.Valid model_relativeHlawka320Band0BoxCap560201 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560201_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_22_valid : leaf_relativeHlawka320Band0BoxCap560201_22.Valid model_relativeHlawka320Band0BoxCap560201 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560201_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_23_valid : leaf_relativeHlawka320Band0BoxCap560201_23.Valid model_relativeHlawka320Band0BoxCap560201 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560201_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_24_valid : leaf_relativeHlawka320Band0BoxCap560201_24.Valid model_relativeHlawka320Band0BoxCap560201 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560201_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_25_valid : leaf_relativeHlawka320Band0BoxCap560201_25.Valid model_relativeHlawka320Band0BoxCap560201 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560201_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560201_26_valid : leaf_relativeHlawka320Band0BoxCap560201_26.Valid model_relativeHlawka320Band0BoxCap560201 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560201) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560201_26 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560201 : tree_relativeHlawka320Band0BoxCap560201.Valid model_relativeHlawka320Band0BoxCap560201 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560201_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560201_1_valid,leaf_relativeHlawka320Band0BoxCap560201_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560201_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560201_4_valid,leaf_relativeHlawka320Band0BoxCap560201_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560201_6_valid,leaf_relativeHlawka320Band0BoxCap560201_7_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560201_8_valid,⟨leaf_relativeHlawka320Band0BoxCap560201_9_valid,leaf_relativeHlawka320Band0BoxCap560201_10_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560201_11_valid,⟨leaf_relativeHlawka320Band0BoxCap560201_12_valid,leaf_relativeHlawka320Band0BoxCap560201_13_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560201_14_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560201_15_valid,leaf_relativeHlawka320Band0BoxCap560201_16_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560201_17_valid,leaf_relativeHlawka320Band0BoxCap560201_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560201_19_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560201_20_valid,leaf_relativeHlawka320Band0BoxCap560201_21_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560201_22_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560201_23_valid,leaf_relativeHlawka320Band0BoxCap560201_24_valid⟩,leaf_relativeHlawka320Band0BoxCap560201_25_valid⟩,leaf_relativeHlawka320Band0BoxCap560201_26_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560201 (p : ℝ) (hpa : (2051/640 : ℝ)≤p) (hpb : p≤(513/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119436451/102550000 : ℝ) (295623189/128187500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560201.orders model_relativeHlawka320Band0BoxCap560201.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560201,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560201.orders model_relativeHlawka320Band0BoxCap560201.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560201.orders model_relativeHlawka320Band0BoxCap560201.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560201.caps j).Valid (2051/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560200_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560201_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560201_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560200_6_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560201.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560201.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560201,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560201.signs i (model_relativeHlawka320Band0BoxCap560201.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560201 p (2051/640 : ℝ) (513/160:ℚ) (513/353:ℚ) supportGridRelative513d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative513d160n128,support_relativeHlawka320Band0BoxCap560201,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560201 valid_relativeHlawka320Band0BoxCap560201
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (2051/640 : ℝ)≤p) (hb : p≤(513/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (119436451/102550000 : ℝ) (295623189/128187500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560200 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560201 p ha hb X h he ht

#print axioms solution
