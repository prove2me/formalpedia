-- Prove2me | solution 1 for Hlawka320.b0r56p109
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:06:19.582394+00:00
-- url     : https://prove2.me/submissions/f5ca1dc2-ca6f-49ed-969c-33bbb42b1f69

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

def gridExponentsRelative2071d640n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113262846499, 10113262846502), (10226919056941, 10226919056944), (10340966955825, 10340966955828),
  (10455404887549, 10455404887552), (10570231216017, 10570231216020), (10685444324270, 10685444324273), (10801042614115, 10801042614118),
  (10917024505774, 10917024505777), (11033388437537, 11033388437540), (11150132865420, 11150132865423), (11267256262845, 11267256262848),
  (11384757120313, 11384757120316), (11502633945093, 11502633945096), (11620885260923, 11620885260926), (11739509607707, 11739509607710),
  (11858505541227, 11858505541230), (11977871632868, 11977871632871), (12097606469332, 12097606469335), (12217708652379, 12217708652382),
  (12338176798559, 12338176798562), (12459009538962, 12459009538965), (12580205518963, 12580205518966), (12701763397981, 12701763397984),
  (12823681849242, 12823681849245), (12945959559546, 12945959559549), (13068595229040, 13068595229043), (13191587570997, 13191587571000),
  (13314935311598, 13314935311601), (13438637189723, 13438637189726), (13562691956741, 13562691956744), (13687098376312, 13687098376315),
  (13811855224184, 13811855224187), (13936961288006, 13936961288009), (14062415367134, 14062415367137), (14188216272450, 14188216272453),
  (14314362826177, 14314362826180), (14440853861707, 14440853861710), (14567688223425, 14567688223428), (14694864766539, 14694864766542),
  (14822382356918, 14822382356921), (14950239870926, 14950239870929), (15078436195265, 15078436195268), (15206970226819, 15206970226822),
  (15335840872504, 15335840872507), (15465047049115, 15465047049118), (15594587683182, 15594587683185), (15724461710828, 15724461710831),
  (15854668077628, 15854668077631), (15985205738471, 15985205738474), (16116073657426, 16116073657429), (16247270807612, 16247270807615),
  (16378796171064, 16378796171067), (16510648738613, 16510648738616), (16642827509756, 16642827509759), (16775331492538, 16775331492541),
  (16908159703429, 16908159703432), (17041311167211, 17041311167214), (17174784916862, 17174784916865), (17308579993441, 17308579993444),
  (17442695445979, 17442695445982), (17577130331373, 17577130331376), (17711883714275, 17711883714278), (17846954666992, 17846954666995),
  (17982342269382, 17982342269385), (18118045608751, 18118045608754), (18254063779760, 18254063779763), (18390395884320, 18390395884323),
  (18527041031506, 18527041031509), (18663998337458, 18663998337461), (18801266925290, 18801266925293), (18938845925000, 18938845925003),
  (19076734473385, 19076734473388), (19214931713947, 19214931713950), (19353436796817, 19353436796820), (19492248878662, 19492248878665),
  (19631367122610, 19631367122613), (19770790698163, 19770790698166), (19910518781123, 19910518781126), (20050550553510, 20050550553513),
  (20190885203488, 20190885203491), (20331521925286, 20331521925289), (20472459919128, 20472459919131), (20613698391156, 20613698391159),
  (20755236553363, 20755236553366), (20897073623517, 20897073623520), (21039208825096, 21039208825099), (21181641387218, 21181641387221),
  (21324370544575, 21324370544578), (21467395537364, 21467395537367), (21610715611228, 21610715611231), (21754330017185, 21754330017188),
  (21898238011572, 21898238011575), (22042438855978, 22042438855981), (22186931817188, 22186931817191), (22331716167117, 22331716167120),
  (22476791182758, 22476791182761), (22622156146119, 22622156146122), (22767810344169, 22767810344172), (22913753068781, 22913753068784),
  (23059983616676, 23059983616679), (23206501289369, 23206501289372), (23353305393117, 23353305393120), (23500395238865, 23500395238868),
  (23647770142193, 23647770142196), (23795429423267, 23795429423270), (23943372406788, 23943372406791), (24091598421943, 24091598421946),
  (24240106802355, 24240106802358), (24388896886035, 24388896886038), (24537968015337, 24537968015340), (24687319536909, 24687319536912),
  (24836950801646, 24836950801649), (24986861164650, 24986861164653), (25137049985178, 25137049985181), (25287516626606, 25287516626609),
  (25438260456379, 25438260456382), (25589280845972, 25589280845975), (25740577170847, 25740577170850), (25892148810412, 25892148810415),
  (26043995147981, 26043995147984), (26196115570730, 26196115570733), (26348509469663, 26348509469666), (26501176239567, 26501176239570),
  (26654115278978, 26654115278981), (26807325990142, 26807325990145), (26960807778976, 26960807778979), (27114560055033, 27114560055036),
  (27268582231461, 27268582231464)
]

def supportGridRelative2071d640n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative2071d640n128[i.val]!⟩

theorem supportGridValidRelative2071d640n128 : supportGridRelative2071d640n128.Valid (2071/1431:ℚ) (2071/1431:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (207/64 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1195010977667/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (330956844857/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6195010977667/5000000000000 : ℝ) ^ (207/64 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6195010977667/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(207/64:ℚ)) ⟨6195010977667, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14044806179619/10000000000000 : ℝ) ^ (207/64 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14044806179619/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(207/64:ℚ)) ⟨14044806179619, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (207/64 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1351223/1150000:ℚ),(9843491/4312500:ℚ),(709413/1000000:ℚ),(1195010977667/5000000000000:ℚ),(330956844857/2000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap561090_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000367/2500000000000:ℚ),(63057/100000000:ℚ),(74153/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561090_0_valid : cap_relativeHlawka320Band0BoxCap561090_0.Valid (207/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561090_0) (p:=(207/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2999220059/2500000000000:ℚ)⟩,⟨(127474827/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127474827/1000000000000:ℚ),(2999220059/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561090_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2500000000367/2500000000000:ℚ),(74153/25000000:ℚ),(63057/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561090_1_valid : cap_relativeHlawka320Band0BoxCap561090_1.Valid (207/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561090_1) (p:=(207/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(127474827/1000000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(127474827/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561090_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(74153/25000000:ℚ),(74153/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561090_2_valid : cap_relativeHlawka320Band0BoxCap561090_2.Valid (207/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561090_2) (p:=(207/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2999220059/2500000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(2999220059/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561090_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9997080575817/10000000000000:ℚ),(59317/20000000:ℚ),(265083/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561090_3_valid : cap_relativeHlawka320Band0BoxCap561090_3.Valid (207/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561090_3) (p:=(207/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(127474827/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2999220059/2500000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(127474827/1000000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(2999220059/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561090_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997080575817/10000000000000:ℚ),(265083/50000000:ℚ),(59317/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561090_4_valid : cap_relativeHlawka320Band0BoxCap561090_4.Valid (207/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561090_4) (p:=(207/64:ℚ)) (caps:=![⟨(127474827/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127474827/1000000000000:ℚ),(2999220059/2500000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(2999220059/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561090_5 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4998540285109/5000000000000:ℚ),(265083/50000000:ℚ),(15763/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561090_5_valid : cap_relativeHlawka320Band0BoxCap561090_5.Valid (207/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561090_5) (p:=(207/64:ℚ)) (caps:=![⟨(127474827/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127474827/1000000000000:ℚ),(127474827/1000000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(127474827/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561090_6 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9994161694567/10000000000000:ℚ),(530119/100000000:ℚ),(530119/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561090_6_valid : cap_relativeHlawka320Band0BoxCap561090_6.Valid (207/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561090_6) (p:=(207/64:ℚ)) (caps:=![⟨(127474827/1000000000000:ℚ),(127474827/1000000000000:ℚ)⟩,⟨(127474827/1000000000000:ℚ),(2999220059/2500000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(127474827/1000000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(2999220059/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561090_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(997264282373/1000000000000:ℚ),(148183/50000000:ℚ),(1242593/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561090_7_valid : cap_relativeHlawka320Band0BoxCap561090_7.Valid (207/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561090_7) (p:=(207/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2999220059/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(56452375273/5000000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(2999220059/2500000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(56452375273/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561090_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(74153/25000000:ℚ),(1390899/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561090_8_valid : cap_relativeHlawka320Band0BoxCap561090_8.Valid (207/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561090_8) (p:=(207/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(56452375273/5000000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(56452375273/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561090_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(997264282373/1000000000000:ℚ),(1242593/50000000:ℚ),(694877/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561090_9_valid : cap_relativeHlawka320Band0BoxCap561090_9.Valid (207/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561090_9) (p:=(207/64:ℚ)) (caps:=![⟨(2999220059/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(56452375273/5000000000000:ℚ)⟩,⟨(56452375273/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(56452375273/5000000000000:ℚ),(56452375273/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561090_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1390899/100000000:ℚ),(1390899/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561090_10_valid : cap_relativeHlawka320Band0BoxCap561090_10.Valid (207/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561090_10) (p:=(207/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(56452375273/5000000000000:ℚ)⟩,⟨(56452375273/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(56452375273/5000000000000:ℚ),(56452375273/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap561090 : ChartReplay 128 93 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2071d640n128 (by decide) (2071/1431:ℚ) 10929181446434944882367727543571629657630705659205543255954014327632181590678489256680495391993357441240469373380611849123542000055819993629816283047389764340926258395206223857168370431328845221778491588928168278978863577061115098161635387896358042975490299693199686274315969574795079528491329523932838258943967647310370536123443470806996782006167622758266263650096188259293613341551342953187090004845171859399220289890554595651420648743151317341654884291503362948139824380177849452015691304325720052155366669544682175646705060556575485115063317954237732338877238231133533486975858074236983125484614962769054904851548097604913441751469361679450044512446391907054440904510553255599521454841790103139362586151858402912323443620446253378162837889622171123106457447070959167382240811316332464993081466660034823314543703131196789781241705565847499351696488804401930469338004013653515864911135440787138330767192574309911772687049729825062885918126562784875019116182023624589330777038640189111181654006615468103909503798271374004604072738904671210613958018176005580529393535705341224875222594015169910543921651216248613431948302368620063573638519983176387560135742354288444622496642039810967490212415424581704239906991557160945550648800067233402203182581301853892334915060504605045855342526900367464897426024350345932253741769154494913468882264962853472210553296357741905240119355510663472785465720589919342316580954154540301549347063753940566835856924226150919177907397288352316615968004515166340917753747625493244760940519589958080020225801350906116468212308698587358349860827786529408652796503597115147041395387225185588238230557635974240206683328106852211741645976364633217377121969778544806974221985357072381758284448733328158394852115029020545971266871662740949492659820806894509167356434413530198782696837738999458334032891581192173312562266401478817058584592509228344991764630294070156703974768693112206105294023525785955194442223425903150363900081202341207338358155625370584054954903557340675594956043620469878321652953471381349830660890060383476633397651730184141624588681306218679366173126205749708165882909153937984151500505250492575659816964337564680197798529585178020753943333093739898290075634640805783029116322233011564653812650526633275027472061225506891297832077424008348720522681947568577262095819336894911866778085818951363720563641417598625331191554410515681621536187700789338821028905575983369 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap561090_0,cap_relativeHlawka320Band0BoxCap561090_1,cap_relativeHlawka320Band0BoxCap561090_2,cap_relativeHlawka320Band0BoxCap561090_3,cap_relativeHlawka320Band0BoxCap561090_4,cap_relativeHlawka320Band0BoxCap561090_5,cap_relativeHlawka320Band0BoxCap561090_6,cap_relativeHlawka320Band0BoxCap561090_7,cap_relativeHlawka320Band0BoxCap561090_8,cap_relativeHlawka320Band0BoxCap561090_9,cap_relativeHlawka320Band0BoxCap561090_10]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap561090_0 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3516031404461340575681213375324625963150897530269181230475063287582684843613177378588372430046242356803535183930149433023851200788638442927320535342470883657801850353525839542797515383663798443021512885084246738045501982420290125616317320173670529 (-727671411489804697131/179687500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_1 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3516053700634600150826278481188756476548006596319793206809934474447380657517747068616083693806391173676558564250953356316599926699654443383357719698059890123308720529188213325690616408858374245901391918603426090831312106094593445800908823801925761 (-11642816433991160178003/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_2 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3516211779461135782144809915978210663649515395799507087589444296592264590355663339191194567509323555087433971581412731705182539848465013956709030569215194197778452165786694728940659999144047838153544842950547317487077512633694476251111743819038980 (-11643340031962030778451/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_3 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3515929821428964272355310983599373196783546518593778295050710798240439925826914031358714572483775345902234950615758013542421788692929043278054458208378398103856256325645802822652913854141184198976901587052877195586449149069349627794715256180863107 (-11642406122074774573491/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_4 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3516171667186813197648639981878946317979237293595534013795347312730766795075216860447790845269098647650585084215493373186081676777342611434632720778939764546289237200853230772163030498573999480333540551248367256618224359952331531686848700112650502 (-931456570349396343/230000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_5 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3515988010273663896764373291212205124475271044469582537365729528082040080736378603582215238714922560897052737056192746130033227570130086985080519104109592600675709025829928569246730750078479871046641758477892840655547260443015244302199121081069699 (-931407904137746853/230000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_6 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3516195057331190727553862366525271064635159845753215371154414671933486005888059275440580949358036122046121727784701692196660136000490179102387496951838961232963747392015466227885891574749017305118393044978968169176699218960840285693527018681090310 (-2328656923599985886121/575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_7 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3516022053612975519184826126612851946604165961196471007792554074876557080576806682975946291406234190265176059280617130074152152824126200995247374388369001045259282854727316424925352801603566168742092539114245910042930700396661827547639925238362243 (-931416934300887459/230000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_8 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3515958629335069033946281954414926835005417297037286194315198153924136722497702427965433422212638916385349961137652805128819280081512519501226609711906726062458110192284032120542785180414058940777504610064830066529642956902077192074109524978647302 (-2328500325231219892371/575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_9 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3516081180147204284042832820491925308771380736249130426142615667569424631309845739949044152764034849934656141990817008686519372752610765940472168683239742624535682712177194765124172947388207144208774337609028302608885260522889113915069840290431238 (-5821453736761232059701/1437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_10 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3511652680874242817431403367572087196473706445986669109742498815248655997619756623105549603604649354191671785056992294673072781545356184870878818314706583929915242086614306965442087324441027169882274672320325922586445271766918829826872773574869250 (-465129726900395703/115000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_11 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3509883937952058346790221643959977138640501689804365375596311435796596845454632953762398974599845459249853982977343867255141803575725102911940125041603142718053227589095246177087318950218579351784471183318712012623943421001526571588335595393597698 (-1162238645299213067631/287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_12 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3514933864913847070801455518052131349818363300930068407448971836963036137375087908567094635072757953545542663438625143557786714608254263858459403627706429439318021325601836130912968298686935376217193886815639926714974020470865979998083738125660290 (-5819554111535281234497/1437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_13 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3516046511681539807270060529613637804715898911212279513136229564715899127759714596061741519104479916720154781070776875369270783220038375619919205130081864215264639533119094736370606846388971500866198642498025432877624371859154185216881102607827208 (-11642792555787065445687/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_14 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3515913411862195938622446011554875492676059092874072510756867282258811316451724836521663076061039280167468056558841142411902601377746556069855315773946547474151818023378897627242414943454248813343882239278515706603746173996158224006626355063243016 (-1455293982827533131837/359375000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_15 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3515939042042672726018308971796987928952468307525515386635358047701402237329237967450688193640401694497465149353407041006860219685008051726249185754402022333426546231362736262260082392890845110284224149948246224800706464530583986914375670632251520 (-93139493959157073/23000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_16 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3508924082483831876847364538671050179350234221237379460499713625005228515106154249852477523993894644998705625885737995142268475987796931159917725665460407604967224016637125721627687087778482318412283610330683429313919957988792881963060429121126528 (-11619207985362929328003/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_17 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3509814627067660221577468068721025343081139876556856214123288060043751279405286279483555444564189057842207739317679813375363944419522339734308168876644344296383560310345665458853440072991616580763247689968309754653066495832878315175365214376566912 (-11622156805573246128003/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_18 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3512877016883686214457097299609382021920769594328654000253245605925634532406587522985219585280849036200892296359723336036475369572779507151619003098989150874611399662389771771368470862083816964230528067653687151341177161625137811967451841266151552 (-11632297392839803208187/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561090_19 : ReplayLeaf 93 11 := (decodeReplayLeaf 16 3514714523704709253037426893366221202492330309312439009704968585087917509201064848853764143908102588975658245083944850149149330815204250686741451485443029542623456885914867467673635175042541064356698118595677210573342916047149200025651581348581504 (-11638381859621798114193/2875000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap561090 : ChartTree 93 11 :=
  .split 0 false
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.split 1 true
            (.split 2 true
              (.split 0 false
                (.split 1 true
                  (.leaf leaf_relativeHlawka320Band0BoxCap561090_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap561090_1))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap561090_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap561090_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap561090_4)))
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap561090_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap561090_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap561090_7)
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap561090_8)
                        (.leaf leaf_relativeHlawka320Band0BoxCap561090_9))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap561090_10))
            (.leaf leaf_relativeHlawka320Band0BoxCap561090_11))
          (.leaf leaf_relativeHlawka320Band0BoxCap561090_12))
        (.leaf leaf_relativeHlawka320Band0BoxCap561090_13))
      (.leaf leaf_relativeHlawka320Band0BoxCap561090_14))
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0BoxCap561090_15)
            (.leaf leaf_relativeHlawka320Band0BoxCap561090_16))
          (.leaf leaf_relativeHlawka320Band0BoxCap561090_17))
        (.leaf leaf_relativeHlawka320Band0BoxCap561090_18))
      (.leaf leaf_relativeHlawka320Band0BoxCap561090_19))

private def supportIndex_relativeHlawka320Band0BoxCap561090 {n : ℕ} (start : ℕ) (h : start+n≤93)
    (j : Fin n) : Fin 93 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap561090_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap561090.support (supportIndex_relativeHlawka320Band0BoxCap561090 0 (by decide) j)).witness).Valid supportGridRelative2071d640n128 (2071/1431:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561090_through93 : ∀ j : Fin 29, ((model_relativeHlawka320Band0BoxCap561090.support (supportIndex_relativeHlawka320Band0BoxCap561090 64 (by decide) j)).witness).Valid supportGridRelative2071d640n128 (2071/1431:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561090 : ∀ j, ((model_relativeHlawka320Band0BoxCap561090.support j).witness).Valid supportGridRelative2071d640n128 (2071/1431:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561090 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561090_through64 a
    rwa [hEq] at hValid
  by_cases ht93 : j.val<93
  · let a : Fin 29 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561090 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561090_through93 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap561090_0_valid : leaf_relativeHlawka320Band0BoxCap561090_0.Valid model_relativeHlawka320Band0BoxCap561090 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap561090_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_1_valid : leaf_relativeHlawka320Band0BoxCap561090_1.Valid model_relativeHlawka320Band0BoxCap561090 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561090_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_2_valid : leaf_relativeHlawka320Band0BoxCap561090_2.Valid model_relativeHlawka320Band0BoxCap561090 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap561090_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_3_valid : leaf_relativeHlawka320Band0BoxCap561090_3.Valid model_relativeHlawka320Band0BoxCap561090 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap561090_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_4_valid : leaf_relativeHlawka320Band0BoxCap561090_4.Valid model_relativeHlawka320Band0BoxCap561090 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561090_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_5_valid : leaf_relativeHlawka320Band0BoxCap561090_5.Valid model_relativeHlawka320Band0BoxCap561090 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap561090_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_6_valid : leaf_relativeHlawka320Band0BoxCap561090_6.Valid model_relativeHlawka320Band0BoxCap561090 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561090_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_7_valid : leaf_relativeHlawka320Band0BoxCap561090_7.Valid model_relativeHlawka320Band0BoxCap561090 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap561090_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_8_valid : leaf_relativeHlawka320Band0BoxCap561090_8.Valid model_relativeHlawka320Band0BoxCap561090 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap561090_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_9_valid : leaf_relativeHlawka320Band0BoxCap561090_9.Valid model_relativeHlawka320Band0BoxCap561090 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561090_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_10_valid : leaf_relativeHlawka320Band0BoxCap561090_10.Valid model_relativeHlawka320Band0BoxCap561090 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561090_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_11_valid : leaf_relativeHlawka320Band0BoxCap561090_11.Valid model_relativeHlawka320Band0BoxCap561090 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561090_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_12_valid : leaf_relativeHlawka320Band0BoxCap561090_12.Valid model_relativeHlawka320Band0BoxCap561090 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561090_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_13_valid : leaf_relativeHlawka320Band0BoxCap561090_13.Valid model_relativeHlawka320Band0BoxCap561090 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561090_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_14_valid : leaf_relativeHlawka320Band0BoxCap561090_14.Valid model_relativeHlawka320Band0BoxCap561090 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap561090_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_15_valid : leaf_relativeHlawka320Band0BoxCap561090_15.Valid model_relativeHlawka320Band0BoxCap561090 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap561090_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_16_valid : leaf_relativeHlawka320Band0BoxCap561090_16.Valid model_relativeHlawka320Band0BoxCap561090 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561090_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_17_valid : leaf_relativeHlawka320Band0BoxCap561090_17.Valid model_relativeHlawka320Band0BoxCap561090 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561090_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_18_valid : leaf_relativeHlawka320Band0BoxCap561090_18.Valid model_relativeHlawka320Band0BoxCap561090 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561090_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561090_19_valid : leaf_relativeHlawka320Band0BoxCap561090_19.Valid model_relativeHlawka320Band0BoxCap561090 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561090) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap561090_19 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap561090 : tree_relativeHlawka320Band0BoxCap561090.Valid model_relativeHlawka320Band0BoxCap561090 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561090_0_valid,leaf_relativeHlawka320Band0BoxCap561090_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561090_2_valid,⟨leaf_relativeHlawka320Band0BoxCap561090_3_valid,leaf_relativeHlawka320Band0BoxCap561090_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561090_5_valid,leaf_relativeHlawka320Band0BoxCap561090_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap561090_7_valid,⟨leaf_relativeHlawka320Band0BoxCap561090_8_valid,leaf_relativeHlawka320Band0BoxCap561090_9_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap561090_10_valid⟩,leaf_relativeHlawka320Band0BoxCap561090_11_valid⟩,leaf_relativeHlawka320Band0BoxCap561090_12_valid⟩,leaf_relativeHlawka320Band0BoxCap561090_13_valid⟩,leaf_relativeHlawka320Band0BoxCap561090_14_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561090_15_valid,leaf_relativeHlawka320Band0BoxCap561090_16_valid⟩,leaf_relativeHlawka320Band0BoxCap561090_17_valid⟩,leaf_relativeHlawka320Band0BoxCap561090_18_valid⟩,leaf_relativeHlawka320Band0BoxCap561090_19_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap561090 (p : ℝ) (hpa : (207/64 : ℝ)≤p) (hpb : p≤(2071/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1351223/1150000 : ℝ) (9843491/4312500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap561090.orders model_relativeHlawka320Band0BoxCap561090.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap561090,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap561090.orders model_relativeHlawka320Band0BoxCap561090.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap561090.orders model_relativeHlawka320Band0BoxCap561090.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap561090.caps j).Valid (207/64 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap561090_0_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_1_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_2_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_3_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_4_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_5_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_6_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_7_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_8_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_9_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_10_valid
  have hExtra : model_relativeHlawka320Band0BoxCap561090.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap561090.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap561090,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap561090.signs i (model_relativeHlawka320Band0BoxCap561090.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap561090 p (207/64 : ℝ) (2071/640:ℚ) (2071/1431:ℚ) supportGridRelative2071d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2071d640n128,support_relativeHlawka320Band0BoxCap561090,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap561090 valid_relativeHlawka320Band0BoxCap561090
private def cap_relativeHlawka320Band0BoxCap561091_5 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9995338257067/10000000000000:ℚ),(530119/100000000:ℚ),(341869/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561091_5_valid : cap_relativeHlawka320Band0BoxCap561091_5.Valid (207/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561091_5) (p:=(207/64:ℚ)) (caps:=![⟨(127474827/1000000000000:ℚ),(127474827/1000000000000:ℚ)⟩,⟨(127474827/1000000000000:ℚ),(4731181371/10000000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(127474827/1000000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(4731181371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561091_6 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9991809345697/10000000000000:ℚ),(529993/100000000:ℚ),(71837/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561091_6_valid : cap_relativeHlawka320Band0BoxCap561091_6.Valid (207/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561091_6) (p:=(207/64:ℚ)) (caps:=![⟨(127474827/1000000000000:ℚ),(4731181371/10000000000000:ℚ)⟩,⟨(127474827/1000000000000:ℚ),(2999220059/2500000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(4731181371/10000000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(2999220059/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561091_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(997264282373/1000000000000:ℚ),(1242593/50000000:ℚ),(148183/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561091_8_valid : cap_relativeHlawka320Band0BoxCap561091_8.Valid (207/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561091_8) (p:=(207/64:ℚ)) (caps:=![⟨(2999220059/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2999220059/2500000000000:ℚ),(2999220059/2500000000000:ℚ)⟩,⟨(56452375273/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(56452375273/5000000000000:ℚ),(2999220059/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561091_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1390899/100000000:ℚ),(74153/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561091_9_valid : cap_relativeHlawka320Band0BoxCap561091_9.Valid (207/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561091_9) (p:=(207/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2999220059/2500000000000:ℚ)⟩,⟨(56452375273/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(56452375273/5000000000000:ℚ),(2999220059/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561091_12 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(997264282373/1000000000000:ℚ),(694877/50000000:ℚ),(1242593/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561091_12_valid : cap_relativeHlawka320Band0BoxCap561091_12.Valid (207/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561091_12) (p:=(207/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2999220059/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(56452375273/5000000000000:ℚ)⟩,⟨(56452375273/5000000000000:ℚ),(2999220059/2500000000000:ℚ)⟩,⟨(56452375273/5000000000000:ℚ),(56452375273/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap561091 : ChartReplay 128 184 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2071d640n128 (by decide) (2071/1431:ℚ) 81681400692558291346979503082207612994986138372008793725548860838959750139017737503393451570367955950777148471286242326994455015424295919661908251734291653083073531657264880576462436238140234023480337928298586052961641542373256069097707921662370234817400087246189099575439490613331353772385051578210844505897608840618079078723136777102060266915928105706614898977848548237651831196122598235995706139427792221162816241047555817279744080025399545727649103984214164044188386155610397747791325944110273285990967866253945480666806806130978487118647547029468331308213413788935497420044137702026949923686791560341739157488995430871080191276913877205523016726489509792072748819305560494235857138248680156948528787985713727643668544539635109908031186194055381095988168437960419622717178462915200965848253102580525686414955665365007955535279601953739666576101304792269220632194716847649123070195276737434274540984516972745972444223582128812296058962657810981859415800343887333451719932502840654773005954258091537597424608378326636196918364447030600638151106338772203300690812581726348168760542901596366040921574996648690105732324512157806342548098112359900209551018322097843033382702552405473808021068541857633083064319366803038221652789941492218212686735521223832123632274093225282561118247441335301467591215824879717807588664549634437665463289764516346372345033912322751740420899019635971979148361893061872577251083040277272609629390958461562568743195173863765946630655995554506878288363752120455259903628881322249193385000816417630433056997339116126972658824707700847816639258989557697972713647964528621404959297290162090841940615708398613411598765015951347254245064300469849421228942111589534309546725533655548987479190959629797301626896923350758287050283285947637494207660668755705288992154124727521398017944986186870326975239772912501834638272971237513523465551671328644902379905739321545607553334984720569598182906228323308655303936033685893762227797820136998839602128075585992257890566744196566001574320564460675123340523891354370633361560694330268786988625982512979596162953186542173271180793196712022419701314445601190039283644944994086744751083556134127533746932636739662589328191348242861288501800089617401680898291628268816406592000168647918748462189629574324865831562130521546966344549144657603343366576767765116936286138809114102780134449762642580011014461210314304627396092277792295836030211522371925693947194513981791639304178310434321613454402611653094171463313008202294952440568358565819266334299637074110821487866063039976533905694564299369982143596361041370299430886384880479870336088405126737325457476507568742743230994304377660530348718471354354558774735691393887117046488970967561071190275796843413811577351237179512818108318312294968336459701249173781141010729545347730824079098720925786699357704667722872235886004666098842028524004969691559253238357367388295385487281215927265372369081858491618535146546334455604412595729663002997643025422013808999581362019569646570019989873704398101362551852644957284965985753368203313887681245611810523069319637730661894102693361106796980004242462117632689658378853938320652277440900536211854232169866209283588307431702500993400458042247835753809705750548904684890686102776513997619353340028622946591496064570271698618875153884457096048904011115956147641737181825269431228617074740050386027517707288038685627637298246596449036739205609523403241110107008454320081895650026015964792958002406647404089802362777838931580043899994831275666241150734166078802383483294459138784129361478790930236759121469122876514564888244131340387234165738694171978294873623571756044671514978778026188110969221644213787284638525935572057297032036209860379366986207754959161798017810409405591141111344707902914758392986018481374929937521004715990453627171562452623807134603038659162705439288830569080271424768839716709406293623324644765642199594913042832440565692621474460723510872831956303916739636829332503033801919652558926147250714426525769062018827095672585620462248706222019370429321553190041056167885837184329927279409662851557823166647107944004723853018937595858528582502030541060213259854174864771208721970623264924125038056864255596637760312911434762998725601303279814919963961247904158014105838534237578278882682848810865422772270196056200361668003388530661178742922504082357792876549292643596569199633905487431325324034290232551140489737442559096990619948296598384416101842764762841087681156594645735562848471828320544705013986779046410999734964157863095663781427754259134684678204112902608808894716661835082622252860426679529937110683801822433723132894090298717511830096583567564771424265772528693670108549114920118227176667869106713510251940874698008842628771102963124571603889679361003529178732518328626384628037757458296 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap561090_0,cap_relativeHlawka320Band0BoxCap561090_2,cap_relativeHlawka320Band0BoxCap561090_4,cap_relativeHlawka320Band0BoxCap561090_5,cap_relativeHlawka320Band0BoxCap561090_6,cap_relativeHlawka320Band0BoxCap561091_5,cap_relativeHlawka320Band0BoxCap561091_6,cap_relativeHlawka320Band0BoxCap561090_7,cap_relativeHlawka320Band0BoxCap561091_8,cap_relativeHlawka320Band0BoxCap561091_9,cap_relativeHlawka320Band0BoxCap561090_9,cap_relativeHlawka320Band0BoxCap561090_10,cap_relativeHlawka320Band0BoxCap561091_12,cap_relativeHlawka320Band0BoxCap561090_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap561091_0 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3516076700075007771781468872272728720072313720636749302903464899540655725039441218639902778845982048563053509043962629927083427601799567923840313611933803022710581133795949516615043319668887101975491240105620438213104916431938649115879395313815681 (-2910723118398202222899/718750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_1 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3515956623721353177504011622067619663864110988363514444601410590615447094000091607553658951356118972520917987330938668410834713935115865413472019502251442378177689250368881148243968110700098636069585373754213777473346110652675390302944119645823105 (-2910623714937219188577/718750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_2 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3516146844461209406808059844558901351723300174352657210152536917054300779319841067365200726599496478796306827339302390927594120019757953268914329236884032365475015697634788260108049796144625601122905292902120244917269814158447674198221038376976513 (-5821562384051063613903/1437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_3 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3516148615652543151102852762622739071963463778868990062275082247977312019045813590837190846548569209399669818698831860708350775995315550809857080132521346071005697000407045618228263811039358950493988249521383997139522725201633080775483435062083842 (-727695667895563309119/179687500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_4 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3515983660436123630024100738868063564679297270329014992216588234281666017666734400080359734246601558338856742261260693357573481925166138874026885218596084619009992340629559721183297582371282924516842592024635297578207725392601838782953411504099459 (-11642584601969642528451/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_5 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3516185341825786855227573339941979705524900014531062239641369114633952800390602558609685055825855684556687543841735702743427584093959487962181780826706914940998478571756053225296623195761915249841421186293864060737143922043082613232544740321476868 (-2328650492953896251121/575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_6 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3516043125580460966570266610280774519427206160548088735951745412273232655593804919991117852710850670489008327812808964065021664377883970304916125374453949426909902778975265289719353811508329346770772044774132450691497827036231923087458078113390723 (-11642781438499653489009/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_7 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3515999679298921692630297445234902654897788599481008888929855538465190404027112064866987928823801382246780191431959284117877052535551462314799233847213849323914028260659728214354511152983320135389779838002917260727739959641729698639297415432323332 (-5821318718485150961529/1437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_8 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3516060707259141155815626553055351719219640287413586051279862572514620751749701778730835157013923204202660294550388822993940192561444997856219922248676248114741988155680413673096587673289488443802680529880055222389000079351526742489659790178074884 (-5821419708241456488903/1437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_9 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3515985770237565648436001870456547351973254399183599010673258107034691688619330742343562819908020142671443762652814830423709274221503404812885301851270359396805839243988415642502530820601264840407170894089355244830040739143870170772802658492911747 (-11642591254005362003451/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_10 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3516144031392620773214488280898711083564654139003028284122833130188067068724706129268303505872401999259908759892958691148758765860209497500913944514143316123474548419745036396209963154735540277577775930712137892709159788177818244448496624281862275 (-2328623085818779447629/575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_11 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3516064145454082650839949430237355296399938285181761735881966688504814537073230263123433465816829293308376848564943974219863223627186254330707053752353372270477672347680084374271674880805581475864801801641704679519853406897321907213297473655251075 (-2910712806664338467889/718750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_12 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3516111472728397569189712237834359368111448012335032566950925994274705691364189946999113128622610584340821566866205529389640945243496778884804638183122587897693996172028092514216528330130623759170984241147775106385243178464636397422588148042645764 (-5821503770983430482653/1437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_13 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3516212326446694585401117767298365590861368008386553291671106948650947174901873477580198766026774383107279707994397641233459863200776759003302971391283717628557227656662784243609523729934081013588065094651090438699460041438931080638554329318637829 (-2910835382546944217889/718750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_14 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3515657240292088750741248213336656413187525004855462695304567369085996033472294563940260652901692791653970412481310468753399414910880941525162840742439566040067339753804636430249982723443801223582594032604903970665115473091881990241374663422398594 (-2910375862976722456323/718750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_15 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3516182841320374462843743026495452163901746567935685393316767121259862842844220740848844443593838435929173173572205441704902376801277150332479996985643238299752864724689559978761241503294471273199050077634493024418827511132436080627353991876133124 (-5821621984902282259701/1437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_16 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3511352463943174500350739688057991349630606921579133303796993000036169377353055677980780922056543797674278867503843855140128662570527939142215462038700298273084877118134388085568051588694712806986765482119183208167873028180068943165424283883356417 (-1453406136128288631837/359375000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_17 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3515458007313975487419413394786710162829923785937901560239234540078464444467552548357346039352562113989059489010049915589154458318656974603048022447389150201546092108048798299875201516910968180492852915657743046060235482098411695645626231338254593 (-11640843794156191851693/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_18 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3511132445513820870164897162859310438737472200295929848891476696543925098277980431767217518807570065818530812283485916121986462874193013679233199722244461546111983751132871371198495423571394316909853246012362768368447868442011694748830878166892801 (-1162652030775364156119/287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_19 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3515627182133278206376519086439244303357034890468624898922638643602280314428076088830196290348532645276771960285749851025004793029595662895664954918596971028775785623106055083788804537406019629311802660774183723890876573100398863565012177516613760 (-11641404010850197465503/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_20 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3514536492928737550974475485479151435018229012308223746950500514461103780662215702299572928871149117784290053658674083742259614446133334636017020015774079236548623639413976370598192105644045061216626223158622255343434564321224979186266308875059328 (-1163779233510552499869/287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_21 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3512851204374690021781398553462990676921355398585130023941829578294134175488407235786671471121974726426877343255906312475449895206623025963590919827886841673759989399870977203999473363245723066366964849226391125726484259749836984280706273605529728 (-145402647728411741061/35937500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_22 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3515661511988835122069180692906258939273337498537099469031831690398778915654555246376886735220694808062449414465810075414018335014616656408091044713027737774627739312814595590819826622938938923074886848081921423664830185686838319263186486853583105 (-1164151783719160476381/287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_23 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3515377339967496578695316777582704782721522467658187104812526609005927118190682284824971072067450061670348029474399214335392610285780966929295341148880259705680770582056924189940996480625628096849927809452339042859602654043260206931594066053513480 (-11640576609228798212883/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_24 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3514105832965326533804761324100399848700128298932134345347179721067284470522496011390322439846785376156418617229229857144757323030779303569729771349879415775341246315112328712157931461397923667826652560674649966162360854236689193718293999876522249 (-11636366333400880326693/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_25 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3515626791429308030576584241702213238465448797588255820685373716005138194293294896344438620750976575405945796828794106363799050034433377476055752711529768745990113370538566638580407482531284728091895700107813218787705203402870902749340460000518274 (-11641403023491335440503/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_26 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3514245861268417411323538540228627903935669842281388132545199634484569775595197828144169413084353694674530815379639961925958430475716072170560131945603106640145904902381548817947059864934151693323757043347248672968697314463708842405692124010942594 (-11636830014187115408187/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_27 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3513201066756964956900948406249468615577206033170072209575542099929495800263823476124638481857651536265123151710954570902281435144437934561092392165501383781176511371786244582218769165190898625724847858145914227003449190144207966255864146621788290 (-11633370260250100075383/2875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561091_28 : ReplayLeaf 184 14 := (decodeReplayLeaf 16 3511687557715358342191247027823475665411466997191284215799670865549923353259314507526713548901278263115988750640151969255220257413762481919730177302554407326917104136040524177331201175987064563989803446349217513550573700486112480908025726100242562 (-11628358944668288928003/2875000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap561091 : ChartTree 184 14 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap561091_0)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap561091_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap561091_2)))
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap561091_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap561091_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap561091_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap561091_6)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap561091_7)
                        (.leaf leaf_relativeHlawka320Band0BoxCap561091_8)))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap561091_9)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap561091_10)
                          (.leaf leaf_relativeHlawka320Band0BoxCap561091_11)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap561091_12)
                        (.split 2 true
                          (.split 0 true
                            (.leaf leaf_relativeHlawka320Band0BoxCap561091_13)
                            (.leaf leaf_relativeHlawka320Band0BoxCap561091_14))
                          (.leaf leaf_relativeHlawka320Band0BoxCap561091_15)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap561091_16))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap561091_17)
              (.leaf leaf_relativeHlawka320Band0BoxCap561091_18)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561091_19)
              (.leaf leaf_relativeHlawka320Band0BoxCap561091_20))
            (.leaf leaf_relativeHlawka320Band0BoxCap561091_21)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap561091_22)
          (.leaf leaf_relativeHlawka320Band0BoxCap561091_23)))
      (.leaf leaf_relativeHlawka320Band0BoxCap561091_24))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap561091_25)
          (.leaf leaf_relativeHlawka320Band0BoxCap561091_26))
        (.leaf leaf_relativeHlawka320Band0BoxCap561091_27))
      (.leaf leaf_relativeHlawka320Band0BoxCap561091_28))

private def supportIndex_relativeHlawka320Band0BoxCap561091 {n : ℕ} (start : ℕ) (h : start+n≤184)
    (j : Fin n) : Fin 184 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap561091_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap561091.support (supportIndex_relativeHlawka320Band0BoxCap561091 0 (by decide) j)).witness).Valid supportGridRelative2071d640n128 (2071/1431:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561091_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap561091.support (supportIndex_relativeHlawka320Band0BoxCap561091 64 (by decide) j)).witness).Valid supportGridRelative2071d640n128 (2071/1431:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561091_through184 : ∀ j : Fin 56, ((model_relativeHlawka320Band0BoxCap561091.support (supportIndex_relativeHlawka320Band0BoxCap561091 128 (by decide) j)).witness).Valid supportGridRelative2071d640n128 (2071/1431:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561091 : ∀ j, ((model_relativeHlawka320Band0BoxCap561091.support j).witness).Valid supportGridRelative2071d640n128 (2071/1431:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561091 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561091_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561091 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561091_through128 a
    rwa [hEq] at hValid
  by_cases ht184 : j.val<184
  · let a : Fin 56 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561091 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561091_through184 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap561091_0_valid : leaf_relativeHlawka320Band0BoxCap561091_0.Valid model_relativeHlawka320Band0BoxCap561091 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap561091_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_1_valid : leaf_relativeHlawka320Band0BoxCap561091_1.Valid model_relativeHlawka320Band0BoxCap561091 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap561091_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_2_valid : leaf_relativeHlawka320Band0BoxCap561091_2.Valid model_relativeHlawka320Band0BoxCap561091 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap561091_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_3_valid : leaf_relativeHlawka320Band0BoxCap561091_3.Valid model_relativeHlawka320Band0BoxCap561091 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap561091_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_4_valid : leaf_relativeHlawka320Band0BoxCap561091_4.Valid model_relativeHlawka320Band0BoxCap561091 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap561091_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_5_valid : leaf_relativeHlawka320Band0BoxCap561091_5.Valid model_relativeHlawka320Band0BoxCap561091 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561091_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_6_valid : leaf_relativeHlawka320Band0BoxCap561091_6.Valid model_relativeHlawka320Band0BoxCap561091 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap561091_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_7_valid : leaf_relativeHlawka320Band0BoxCap561091_7.Valid model_relativeHlawka320Band0BoxCap561091 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap561091_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_8_valid : leaf_relativeHlawka320Band0BoxCap561091_8.Valid model_relativeHlawka320Band0BoxCap561091 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561091_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_9_valid : leaf_relativeHlawka320Band0BoxCap561091_9.Valid model_relativeHlawka320Band0BoxCap561091 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap561091_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_10_valid : leaf_relativeHlawka320Band0BoxCap561091_10.Valid model_relativeHlawka320Band0BoxCap561091 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap561091_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_11_valid : leaf_relativeHlawka320Band0BoxCap561091_11.Valid model_relativeHlawka320Band0BoxCap561091 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561091_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_12_valid : leaf_relativeHlawka320Band0BoxCap561091_12.Valid model_relativeHlawka320Band0BoxCap561091 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap561091_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_13_valid : leaf_relativeHlawka320Band0BoxCap561091_13.Valid model_relativeHlawka320Band0BoxCap561091 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap561091_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_14_valid : leaf_relativeHlawka320Band0BoxCap561091_14.Valid model_relativeHlawka320Band0BoxCap561091 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561091_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_15_valid : leaf_relativeHlawka320Band0BoxCap561091_15.Valid model_relativeHlawka320Band0BoxCap561091 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561091_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_16_valid : leaf_relativeHlawka320Band0BoxCap561091_16.Valid model_relativeHlawka320Band0BoxCap561091 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561091_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_17_valid : leaf_relativeHlawka320Band0BoxCap561091_17.Valid model_relativeHlawka320Band0BoxCap561091 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap561091_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_18_valid : leaf_relativeHlawka320Band0BoxCap561091_18.Valid model_relativeHlawka320Band0BoxCap561091 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561091_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_19_valid : leaf_relativeHlawka320Band0BoxCap561091_19.Valid model_relativeHlawka320Band0BoxCap561091 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap561091_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_20_valid : leaf_relativeHlawka320Band0BoxCap561091_20.Valid model_relativeHlawka320Band0BoxCap561091 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561091_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_21_valid : leaf_relativeHlawka320Band0BoxCap561091_21.Valid model_relativeHlawka320Band0BoxCap561091 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561091_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_22_valid : leaf_relativeHlawka320Band0BoxCap561091_22.Valid model_relativeHlawka320Band0BoxCap561091 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561091_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_23_valid : leaf_relativeHlawka320Band0BoxCap561091_23.Valid model_relativeHlawka320Band0BoxCap561091 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561091_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_24_valid : leaf_relativeHlawka320Band0BoxCap561091_24.Valid model_relativeHlawka320Band0BoxCap561091 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561091_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_25_valid : leaf_relativeHlawka320Band0BoxCap561091_25.Valid model_relativeHlawka320Band0BoxCap561091 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap561091_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_26_valid : leaf_relativeHlawka320Band0BoxCap561091_26.Valid model_relativeHlawka320Band0BoxCap561091 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561091_26 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_27_valid : leaf_relativeHlawka320Band0BoxCap561091_27.Valid model_relativeHlawka320Band0BoxCap561091 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap561091_27 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561091_28_valid : leaf_relativeHlawka320Band0BoxCap561091_28.Valid model_relativeHlawka320Band0BoxCap561091 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561091) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561091_28 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap561091 : tree_relativeHlawka320Band0BoxCap561091.Valid model_relativeHlawka320Band0BoxCap561091 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561091_0_valid,⟨leaf_relativeHlawka320Band0BoxCap561091_1_valid,leaf_relativeHlawka320Band0BoxCap561091_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561091_3_valid,⟨leaf_relativeHlawka320Band0BoxCap561091_4_valid,leaf_relativeHlawka320Band0BoxCap561091_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561091_6_valid,⟨leaf_relativeHlawka320Band0BoxCap561091_7_valid,leaf_relativeHlawka320Band0BoxCap561091_8_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561091_9_valid,⟨leaf_relativeHlawka320Band0BoxCap561091_10_valid,leaf_relativeHlawka320Band0BoxCap561091_11_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap561091_12_valid,⟨⟨leaf_relativeHlawka320Band0BoxCap561091_13_valid,leaf_relativeHlawka320Band0BoxCap561091_14_valid⟩,leaf_relativeHlawka320Band0BoxCap561091_15_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap561091_16_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap561091_17_valid,leaf_relativeHlawka320Band0BoxCap561091_18_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561091_19_valid,leaf_relativeHlawka320Band0BoxCap561091_20_valid⟩,leaf_relativeHlawka320Band0BoxCap561091_21_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap561091_22_valid,leaf_relativeHlawka320Band0BoxCap561091_23_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap561091_24_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561091_25_valid,leaf_relativeHlawka320Band0BoxCap561091_26_valid⟩,leaf_relativeHlawka320Band0BoxCap561091_27_valid⟩,leaf_relativeHlawka320Band0BoxCap561091_28_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap561091 (p : ℝ) (hpa : (207/64 : ℝ)≤p) (hpb : p≤(2071/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1351223/1150000 : ℝ) (9843491/4312500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap561091.orders model_relativeHlawka320Band0BoxCap561091.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap561091,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap561091.orders model_relativeHlawka320Band0BoxCap561091.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap561091.orders model_relativeHlawka320Band0BoxCap561091.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap561091.caps j).Valid (207/64 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap561090_0_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_2_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_4_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_5_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_6_valid
    · exact cap_relativeHlawka320Band0BoxCap561091_5_valid
    · exact cap_relativeHlawka320Band0BoxCap561091_6_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_7_valid
    · exact cap_relativeHlawka320Band0BoxCap561091_8_valid
    · exact cap_relativeHlawka320Band0BoxCap561091_9_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_9_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_10_valid
    · exact cap_relativeHlawka320Band0BoxCap561091_12_valid
    · exact cap_relativeHlawka320Band0BoxCap561090_8_valid
  have hExtra : model_relativeHlawka320Band0BoxCap561091.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap561091.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap561091,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap561091.signs i (model_relativeHlawka320Band0BoxCap561091.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap561091 p (207/64 : ℝ) (2071/640:ℚ) (2071/1431:ℚ) supportGridRelative2071d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2071d640n128,support_relativeHlawka320Band0BoxCap561091,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap561091 valid_relativeHlawka320Band0BoxCap561091
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (207/64 : ℝ)≤p) (hb : p≤(2071/640 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1351223/1150000 : ℝ) (9843491/4312500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap561090 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap561091 p ha hb X h he ht

#print axioms solution
