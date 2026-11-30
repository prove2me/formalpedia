-- Prove2me | solution 1 for Hlawka330.b1r38
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:46:25.179738+00:00
-- url     : https://prove2.me/submissions/27cc0bf6-86bf-452a-90fe-59d758491d22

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

def gridExponentsRelative27d8n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111202060639, 10111202060642), (10222767677772, 10222767677775), (10334695229665, 10334695229668),
  (10446983114162, 10446983114165), (10559629748302, 10559629748305), (10672633567948, 10672633567951), (10785993027425, 10785993027428),
  (10899706599161, 10899706599164), (11013772773350, 11013772773353), (11128190057612, 11128190057615), (11242956976671, 11242956976674),
  (11358072072033, 11358072072036), (11473533901679, 11473533901682), (11589341039764, 11589341039767), (11705492076319, 11705492076322),
  (11821985616969, 11821985616972), (11938820282648, 11938820282651), (12055994709334, 12055994709337), (12173507547772, 12173507547775),
  (12291357463227, 12291357463230), (12409543135219, 12409543135222), (12528063257285, 12528063257288), (12646916536731, 12646916536734),
  (12766101694402, 12766101694405), (12885617464448, 12885617464451), (13005462594100, 13005462594103), (13125635843453, 13125635843456),
  (13246135985249, 13246135985252), (13366961804670, 13366961804673), (13488112099129, 13488112099132), (13609585678077, 13609585678080),
  (13731381362802, 13731381362805), (13853497986239, 13853497986242), (13975934392784, 13975934392787), (14098689438111, 14098689438114),
  (14221761988995, 14221761988998), (14345150923133, 14345150923136), (14468855128978, 14468855128981), (14592873505568, 14592873505571),
  (14717204962364, 14717204962367), (14841848419090, 14841848419093), (14966802805575, 14966802805578), (15092067061600, 15092067061603),
  (15217640136749, 15217640136752), (15343520990260, 15343520990263), (15469708590881, 15469708590884), (15596201916730, 15596201916733),
  (15722999955157, 15722999955160), (15850101702607, 15850101702610), (15977506164489, 15977506164492), (16105212355044, 16105212355047),
  (16233219297218, 16233219297221), (16361526022541, 16361526022544), (16490131570998, 16490131571001), (16619034990914, 16619034990917),
  (16748235338835, 16748235338838), (16877731679411, 16877731679414), (17007523085287, 17007523085290), (17137608636986, 17137608636989),
  (17267987422805, 17267987422808), (17398658538707, 17398658538710), (17529621088217, 17529621088220), (17660874182317, 17660874182320),
  (17792416939346, 17792416939349), (17924248484902, 17924248484905), (18056367951745, 18056367951748), (18188774479702, 18188774479705),
  (18321467215570, 18321467215573), (18454445313029, 18454445313032), (18587707932549, 18587707932552), (18721254241302, 18721254241305),
  (18855083413074, 18855083413077), (18989194628182, 18989194628185), (19123587073388, 19123587073391), (19258259941819, 19258259941822),
  (19393212432883, 19393212432886), (19528443752191, 19528443752194), (19663953111480, 19663953111483), (19799739728534, 19799739728537),
  (19935802827110, 19935802827113), (20072141636864, 20072141636867), (20208755393277, 20208755393280), (20345643337586, 20345643337589),
  (20482804716708, 20482804716711), (20620238783178, 20620238783181), (20757944795076, 20757944795079), (20895922015962, 20895922015965),
  (21034169714808, 21034169714811), (21172687165938, 21172687165941), (21311473648960, 21311473648963), (21450528448704, 21450528448707),
  (21589850855161, 21589850855164), (21729440163425, 21729440163428), (21869295673630, 21869295673633), (22009416690890, 22009416690893),
  (22149802525249, 22149802525252), (22290452491613, 22290452491616), (22431365909706, 22431365909709), (22572542104005, 22572542104008),
  (22713980403692, 22713980403695), (22855680142598, 22855680142601), (22997640659153, 22997640659156), (23139861296332, 23139861296335),
  (23282341401604, 23282341401607), (23425080326885, 23425080326888), (23568077428485, 23568077428488), (23711332067064, 23711332067067),
  (23854843607577, 23854843607580), (23998611419237, 23998611419240), (24142634875459, 24142634875462), (24286913353822, 24286913353825),
  (24431446236017, 24431446236020), (24576232907809, 24576232907812), (24721272758990, 24721272758993), (24866565183338, 24866565183341),
  (25012109578571, 25012109578574), (25157905346310, 25157905346313), (25303951892036, 25303951892039), (25450248625047, 25450248625050),
  (25596794958422, 25596794958425), (25743590308980, 25743590308983), (25890634097239, 25890634097242), (26037925747384, 26037925747387),
  (26185464687222, 26185464687225), (26333250348149, 26333250348152), (26481282165114, 26481282165117), (26629559576579, 26629559576582),
  (26778082024488, 26778082024491)
]

def supportGridRelative27d8n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative27d8n128[i.val]!⟩

theorem supportGridValidRelative27d8n128 : supportGridRelative27d8n128.Valid (27/19:ℚ) (27/19:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (539/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2284558518171/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1571239419113/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12284558518171/10000000000000 : ℝ) ^ (539/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12284558518171/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(539/160:ℚ)) ⟨12284558518171, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3463949484321/2500000000000 : ℝ) ^ (539/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3463949484321/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(539/160:ℚ)) ⟨3463949484321, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (539/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(276283817/225706250:ℚ),(9811332849/4514125000:ℚ),(720403/1000000:ℚ),(2284558518171/10000000000000:ℚ),(1571239419113/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0380_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2607/6250000:ℚ),(215377/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0380_0_valid : cap_relativeHlawka330Band1Box0380_0.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0380_0) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(878255359/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(878255359/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0380_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(215377/100000000:ℚ),(215377/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0380_1_valid : cap_relativeHlawka330Band1Box0380_1.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0380_1) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0380_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997829195021/10000000000000:ℚ),(389041/100000000:ℚ),(215363/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0380_2_valid : cap_relativeHlawka330Band1Box0380_2.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0380_2) (p:=(539/160:ℚ)) (caps:=![⟨(878255359/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(878255359/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0380_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(215377/100000000:ℚ),(2607/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0380_3_valid : cap_relativeHlawka330Band1Box0380_3.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0380_3) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(878255359/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(878255359/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0380_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9997829195021/10000000000000:ℚ),(215363/100000000:ℚ),(389041/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0380_4_valid : cap_relativeHlawka330Band1Box0380_4.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0380_4) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(878255359/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(878255359/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0380_5 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(999782919389/1000000000000:ℚ),(389041/100000000:ℚ),(41709/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0380_5_valid : cap_relativeHlawka330Band1Box0380_5.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0380_5) (p:=(539/160:ℚ)) (caps:=![⟨(878255359/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(878255359/10000000000000:ℚ),(878255359/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(878255359/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0380_6 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9995658670021/10000000000000:ℚ),(389017/100000000:ℚ),(389017/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0380_6_valid : cap_relativeHlawka330Band1Box0380_6.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0380_6) (p:=(539/160:ℚ)) (caps:=![⟨(878255359/10000000000000:ℚ),(878255359/10000000000000:ℚ)⟩,⟨(878255359/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(878255359/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0380_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977656584969/10000000000000:ℚ),(40057/2000000:ℚ),(215239/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0380_7_valid : cap_relativeHlawka330Band1Box0380_7.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0380_7) (p:=(539/160:ℚ)) (caps:=![⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0380_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977656584969/10000000000000:ℚ),(215239/100000000:ℚ),(40057/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0380_8_valid : cap_relativeHlawka330Band1Box0380_8.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0380_8) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0380_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001603/2000000000000:ℚ),(1109113/100000000:ℚ),(215377/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0380_9_valid : cap_relativeHlawka330Band1Box0380_9.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0380_9) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0380_10 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001603/2000000000000:ℚ),(215377/100000000:ℚ),(1109113/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0380_10_valid : cap_relativeHlawka330Band1Box0380_10.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0380_10) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0380_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995531316603/2000000000000:ℚ),(110841/10000000:ℚ),(40057/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0380_11_valid : cap_relativeHlawka330Band1Box0380_11.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0380_11) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0380_12 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1995531316603/2000000000000:ℚ),(40057/2000000:ℚ),(110841/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0380_12_valid : cap_relativeHlawka330Band1Box0380_12.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0380_12) (p:=(539/160:ℚ)) (caps:=![⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0380_13 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001603/2000000000000:ℚ),(1109113/100000000:ℚ),(1109113/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0380_13_valid : cap_relativeHlawka330Band1Box0380_13.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0380_13) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0380 : ChartReplay 128 69 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n128 (by decide) (27/19:ℚ) 11584362508780078982453481072765142785379189864450000379779505266619031248898120531513672974219410287000888654481757626722717221914627950272749818042930370465717420447073201728023484928152492027947490873943402838536990108754927666134388823003439347386735383694463959165782143027709867966756257822864040059354824171142178925255800133247922015945215554112711087885189420210394816058775846639045466584929042899792316376816938747315208752500162879546756047239145871666864638641577359738596619715323648359157544658887253750941583198892931302109780680661055469164429254955918887922716367557631360083319136973340131353422575658769998824124830952811148350453445220054479755188177473511681091488079981193875658284597531736437042341913133620681936078323964899308038939310071760013209108329460788217275483367667190742018554627734317936140587011733490899369515623461703485484423557434365617058757642668618321922140663937729496308831791423175880566875452722669535283755797550014572393355220031855770268108822106130616604201880785920072272782114726357617885202480240018875178067147749933944664727410292969206010688951373008466229831252665625186051175366516076061936441923815331092871433456818111359430346902209182324310442472406446132598724784349385205815664558862067916308469386857924804249265054995032800016814210823160010668806113413109675118423507608987978374952063747495473252508845928739213043072147189345021981972355316897186992544819919020250122652695593520213101398797578760826960696209320721554873790823418070420291540635912081454219938008822724794634978174663266443714364031373037618785899246287715899872393964169895105587224945923284901585202478086540921673275243946517558781295981374364245990634775927377931793039100466984829912715049490152077123154358451859985908453480672144302759262669 j.val
  caps := ![cap_relativeHlawka330Band1Box0380_0,cap_relativeHlawka330Band1Box0380_1,cap_relativeHlawka330Band1Box0380_2,cap_relativeHlawka330Band1Box0380_3,cap_relativeHlawka330Band1Box0380_4,cap_relativeHlawka330Band1Box0380_5,cap_relativeHlawka330Band1Box0380_6,cap_relativeHlawka330Band1Box0380_7,cap_relativeHlawka330Band1Box0380_8,cap_relativeHlawka330Band1Box0380_9,cap_relativeHlawka330Band1Box0380_10,cap_relativeHlawka330Band1Box0380_11,cap_relativeHlawka330Band1Box0380_12,cap_relativeHlawka330Band1Box0380_13]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0380_0 : ReplayLeaf 69 14 := (decodeReplayLeaf 16 3771834670958576392116390229746087657433301938243737820335490969656036457441810168269483000053708036328359009527192145526032890423286070515554942628818003153926051710880165902590587438288209085632478113475683253732047722317843115391425910487470209 (-78442409482800888663320877/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0380_1 : ReplayLeaf 69 14 := (decodeReplayLeaf 16 3771983477077541406425365557354365352286354525355364034163976779341691783090245687378058804513495339518267279826011357883809374317771955931125501390416915814121673858912481886835544610643974089738463045323742959800434140046866058072227002194612482 (-39222751861169404468604049/9028250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0380_2 : ReplayLeaf 69 14 := (decodeReplayLeaf 16 3771937738666040876370217503674456802778713045004304438223391186688251792943136952681028892854922879663203365575469610260389575879978139451987523347573807270228697822018518587325155088388937547553219300734398192400237614207734586710941110645575938 (-39222276643590990811679049/9028250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0380_3 : ReplayLeaf 69 14 := (decodeReplayLeaf 16 3771689485363072810184365720016009491151413775690455951263824401445877481746548295836606414425888573798600774512240301526933433150844028531941904733542749684417417810746210026643130119393996924823147025868018295316619609430959275939781784727847043 (-9804923772351181436702721/2257062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0380_4 : ReplayLeaf 69 14 := (decodeReplayLeaf 16 3771934352564962110465729441007383205782668594597800431149662051306686767952573561967553972286264501638055852736690535238170779822504978744892521374008056492481501700052443358908586417652663538466998290589538080483210081393472248878537828341403910 (-39222241354083552336363639/9028250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0380_5 : ReplayLeaf 69 14 := (decodeReplayLeaf 16 3767092801054200775155974820791028772065045013835050644174994101279759194163560869438465386339266014151186269082547374145101927423775935252811019662469439992842434032732619111483457865435985468198425011361994626970417158998427354104922468396847361 (-78343792462568532456749271/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0380_6 : ReplayLeaf 69 14 := (decodeReplayLeaf 16 3769328721737588399129324688583012472428802137983967293527773805469826513038451982082565210550997403377654981288586907471348074004955716632166004822814772831916832704055094684879548175660561082132821909810251552318976028063448852591639705682272384 (-78390293301684067839140007/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0380_7 : ReplayLeaf 69 14 := (decodeReplayLeaf 16 3770862755761121086100867972637525875820708165579591635331082928428566237709552722983166234353330721221006423227964191852309486011955549097552866534586719297412398210351600067362508874362150662314031599516805861424836995055185409699025940888055938 (-15684439499970940746185277/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0380_8 : ReplayLeaf 69 14 := (decodeReplayLeaf 16 3771393383847163265471572007489884971675014085166375221693050941677754561515789667389803667781098602915163740124500733873714625808568043218756674850349731922236976058747714706286325743437881058170750612597424809074921888170454308631269348028731658 (-15686646435424825875090831/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0380_9 : ReplayLeaf 69 14 := (decodeReplayLeaf 16 3771436309190074651218454379881727344687161940892528444886669337805584783672617296036374565252180417855354575835672339513028173868721712814772102692048421470598322860114208069255471019006852142822365277177704699358040388161276731722622242598179082 (-15686825081015185232735277/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0380_10 : ReplayLeaf 69 14 := (decodeReplayLeaf 16 3771638850128473158041112698167091487507055954004701971557425802405573559013022970431957490050307961181795032987778997239072647747613275092715557369693887799731449706042553316432243568909047680816902325305665804594264568612980339726992589667528832 (-78438337704684168033856959/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0380_11 : ReplayLeaf 69 14 := (decodeReplayLeaf 16 3766527374267837728682845250185252445542951155131304033692489974321334787347377252273900413024050854879572868788696807595939854578359266610061077984030238014581860774654066267068515188136676183424448371495018441496973280521880277917092687120691328 (-15666406803955726242731523/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0380_12 : ReplayLeaf 69 14 := (decodeReplayLeaf 16 3768283640709891110191498271633750110363242282073561451385054770535472988239413850490847288775499207376950658348345094600303097238307127962602998203009109708064531499382592274703086498706152568353401498110728272017894803312027856838419453064769664 (-78368558500879611845227041/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0380_13 : ReplayLeaf 69 14 := (decodeReplayLeaf 16 3769246621809883789614126679100201280992861694987180623686433675228048148947089421869461284009247510071531464008366599811902861308497642633715274491290059344016790924586254890102587007070107555376430771046049947960212120250364517527337935119937664 (-15677717126999166472910277/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0380_14 : ReplayLeaf 69 14 := (decodeReplayLeaf 16 3769518655961199680488824863804536361205938918169388551663318090732490430646994954058029914607838833170627602597058284473881990095065810928496272725252824599503498817865151198219710796427144131194238887708869259936603244019477645163452261650223232 (-15678848831017262696805831/3611300000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0380 : ChartTree 69 14 :=
  .split 0 false
    (.split 1 false
      (.split 2 true
        (.split 0 true
          (.split 1 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band1Box0380_0)
                (.split 1 true
                  (.leaf leaf_relativeHlawka330Band1Box0380_1)
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band1Box0380_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band1Box0380_3)
                      (.leaf leaf_relativeHlawka330Band1Box0380_4)))))
              (.leaf leaf_relativeHlawka330Band1Box0380_5))
            (.leaf leaf_relativeHlawka330Band1Box0380_6))
          (.leaf leaf_relativeHlawka330Band1Box0380_7))
        (.leaf leaf_relativeHlawka330Band1Box0380_8))
      (.leaf leaf_relativeHlawka330Band1Box0380_9))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0380_10)
            (.leaf leaf_relativeHlawka330Band1Box0380_11))
          (.leaf leaf_relativeHlawka330Band1Box0380_12))
        (.leaf leaf_relativeHlawka330Band1Box0380_13))
      (.leaf leaf_relativeHlawka330Band1Box0380_14))

private def supportIndex_relativeHlawka330Band1Box0380 {n : ℕ} (start : ℕ) (h : start+n≤69)
    (j : Fin n) : Fin 69 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0380_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0380.support (supportIndex_relativeHlawka330Band1Box0380 0 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0380_through69 : ∀ j : Fin 5, ((model_relativeHlawka330Band1Box0380.support (supportIndex_relativeHlawka330Band1Box0380 64 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0380 : ∀ j, ((model_relativeHlawka330Band1Box0380.support j).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0380 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0380_through64 a
    rwa [hEq] at hValid
  by_cases ht69 : j.val<69
  · let a : Fin 5 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0380 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0380_through69 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0380_0_valid : leaf_relativeHlawka330Band1Box0380_0.Valid model_relativeHlawka330Band1Box0380 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0380) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0380_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0380_1_valid : leaf_relativeHlawka330Band1Box0380_1.Valid model_relativeHlawka330Band1Box0380 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0380) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band1Box0380_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0380_2_valid : leaf_relativeHlawka330Band1Box0380_2.Valid model_relativeHlawka330Band1Box0380 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0380) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0380_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0380_3_valid : leaf_relativeHlawka330Band1Box0380_3.Valid model_relativeHlawka330Band1Box0380 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0380) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0380_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0380_4_valid : leaf_relativeHlawka330Band1Box0380_4.Valid model_relativeHlawka330Band1Box0380 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0380) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0380_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0380_5_valid : leaf_relativeHlawka330Band1Box0380_5.Valid model_relativeHlawka330Band1Box0380 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0380) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0380_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0380_6_valid : leaf_relativeHlawka330Band1Box0380_6.Valid model_relativeHlawka330Band1Box0380 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0380) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0380_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0380_7_valid : leaf_relativeHlawka330Band1Box0380_7.Valid model_relativeHlawka330Band1Box0380 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0380) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0380_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0380_8_valid : leaf_relativeHlawka330Band1Box0380_8.Valid model_relativeHlawka330Band1Box0380 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0380) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0380_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0380_9_valid : leaf_relativeHlawka330Band1Box0380_9.Valid model_relativeHlawka330Band1Box0380 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0380) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0380_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0380_10_valid : leaf_relativeHlawka330Band1Box0380_10.Valid model_relativeHlawka330Band1Box0380 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0380) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0380_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0380_11_valid : leaf_relativeHlawka330Band1Box0380_11.Valid model_relativeHlawka330Band1Box0380 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0380) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0380_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0380_12_valid : leaf_relativeHlawka330Band1Box0380_12.Valid model_relativeHlawka330Band1Box0380 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0380) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0380_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0380_13_valid : leaf_relativeHlawka330Band1Box0380_13.Valid model_relativeHlawka330Band1Box0380 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0380) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0380_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0380_14_valid : leaf_relativeHlawka330Band1Box0380_14.Valid model_relativeHlawka330Band1Box0380 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0380) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band1Box0380_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0380 : tree_relativeHlawka330Band1Box0380.Valid model_relativeHlawka330Band1Box0380 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0380_0_valid,⟨leaf_relativeHlawka330Band1Box0380_1_valid,⟨leaf_relativeHlawka330Band1Box0380_2_valid,⟨leaf_relativeHlawka330Band1Box0380_3_valid,leaf_relativeHlawka330Band1Box0380_4_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0380_5_valid⟩,leaf_relativeHlawka330Band1Box0380_6_valid⟩,leaf_relativeHlawka330Band1Box0380_7_valid⟩,leaf_relativeHlawka330Band1Box0380_8_valid⟩,leaf_relativeHlawka330Band1Box0380_9_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0380_10_valid,leaf_relativeHlawka330Band1Box0380_11_valid⟩,leaf_relativeHlawka330Band1Box0380_12_valid⟩,leaf_relativeHlawka330Band1Box0380_13_valid⟩,leaf_relativeHlawka330Band1Box0380_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0380 (p : ℝ) (hpa : (539/160 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (276283817/225706250 : ℝ) (9811332849/4514125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0380.orders model_relativeHlawka330Band1Box0380.signs := by
    simpa only [model_relativeHlawka330Band1Box0380,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0380.orders model_relativeHlawka330Band1Box0380.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0380.orders model_relativeHlawka330Band1Box0380.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0380.caps j).Valid (539/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0380_0_valid
    · exact cap_relativeHlawka330Band1Box0380_1_valid
    · exact cap_relativeHlawka330Band1Box0380_2_valid
    · exact cap_relativeHlawka330Band1Box0380_3_valid
    · exact cap_relativeHlawka330Band1Box0380_4_valid
    · exact cap_relativeHlawka330Band1Box0380_5_valid
    · exact cap_relativeHlawka330Band1Box0380_6_valid
    · exact cap_relativeHlawka330Band1Box0380_7_valid
    · exact cap_relativeHlawka330Band1Box0380_8_valid
    · exact cap_relativeHlawka330Band1Box0380_9_valid
    · exact cap_relativeHlawka330Band1Box0380_10_valid
    · exact cap_relativeHlawka330Band1Box0380_11_valid
    · exact cap_relativeHlawka330Band1Box0380_12_valid
    · exact cap_relativeHlawka330Band1Box0380_13_valid
  have hExtra : model_relativeHlawka330Band1Box0380.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0380.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0380,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0380.signs i (model_relativeHlawka330Band1Box0380.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0380 p (539/160 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n128,support_relativeHlawka330Band1Box0380,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0380 valid_relativeHlawka330Band1Box0380
private def cap_relativeHlawka330Band1Box0381_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9955343197469/10000000000000:ℚ),(100079/5000000:ℚ),(100079/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0381_6_valid : cap_relativeHlawka330Band1Box0381_6.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0381_6) (p:=(539/160:ℚ)) (caps:=![⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0381 : ChartReplay 128 141 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n128 (by decide) (27/19:ℚ) 54942651234383276166312358653824863880311938821516468005570674581741573621055866957579507298191535379377654412681407866145645439379863911125274891131563142414544291111307399310859177652184143613196436526426406235397006466950665481292781935894581681756714559074885914066573440142766112724786480417871958470716140998013117516812406958169903054687066023782380927158816914197917556445470886379387795064546574009041950189314818367350860160987724705745668357462658191027328972497250781670591408913434407778708251490010881849033918222382157990151119574928703986059768064427618638157384663670742389938128982046834760130775119682040908407557646232012400279151561016336381670944976005227942269948634490697907782614569382354205982341305868097896722741605968879961200934522155696299019548186850969621686718545440165753097739416562878676466437505114482212226031942920751713636303674034364602198267732942838531616814150796995972029786609615299181150363329039630176786377844851415801693233861071614747958075341755916387199660001888351009016957092663792497862339652451336182305596942783220023138187574354955978838396464250257736440568771678262263729023048816855912185578056884632400950731270093837310182137418589578832891628274057357747427121567698368758135980977278328354726544034992274627047044563234041869974692981575141923695193313839147466118184440026134734805439175824498773393863567747982484994985419759055836151131131534392130041145602956398346521099456229686212276591949317979474627687088261619668928491518732356304559735995708271176254307215211292371899524074609984793430776446687794237487453652105255429205882442337910478924345658207853794178217580425776013082184116874194882871334128291132056160480891320466141568872855459633590057414559035649406306660037273315296374088125291107746542407755870482812063483420662447439476426947957566017171249897985234509771396109304017821675688870232405117585365668720082049286313202454285447426203177805542078961709015945697150342859521706952585995461260724562971174829165387593882066440741875611263179404325498250865990946529528425083555830174379783874407872696645839056075059363446444610446723895507832749595155927902804033097819306415595233232219187685940953075855734785443306163635285837444091025271012778630043744940147249260807978217594131622122199297018783106184663857842777907210721727979755694908950065134444186984467860259018046334651758966416127629100716672924305790616300898443067968792212229297369967067780255103826174536454220369575987920717932540966106895897998352973222627906814546171556191526233806889644199830746133806773979463933031490647831718945048485204335737832011474445741864334091005692538009025852423376730926751697886491092239032302587108085146979217472823806502790887865110491962370952157679847114100925278041136740716132394001483522968161445414229692782932377838497771335538253762899362157701720126591240301142662886295451430189229206532479148793312406531809351443236687504629730886100434889756396945074159541783387993673400476794934646750351064752810655412715990055100384803278853029590965199850643687249078383715749693571935160038989482521990590994653433281105860972832145121571923142445087062770492458496901399361491018775393165412102128875505167987638427300371381391321615168956586070588945248849073520812792755461294969384141960917385212954313348060974414324166515250509464891130548077666458279455011274396331425895988268671287944650666664233461560446194745307045070852909546776930764108074779059855156114037475103987281949787574970060778187795563729746551314196148779851612087084798771385293507545788641726053775431469544649376485992819262012761213235638553491152630755601040002844004 j.val
  caps := ![cap_relativeHlawka330Band1Box0380_10,cap_relativeHlawka330Band1Box0380_1,cap_relativeHlawka330Band1Box0380_7,cap_relativeHlawka330Band1Box0380_9,cap_relativeHlawka330Band1Box0380_11,cap_relativeHlawka330Band1Box0380_13,cap_relativeHlawka330Band1Box0381_6,cap_relativeHlawka330Band1Box0380_12]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0381_0 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3771483271807349578672758982321059226791938932414268728084095470681952093951647811185315889297795133202274950461444907814207457781456195589109698825791456285572218182259590699140505265070486512914908989149059712710047859462735505288291463768645761 (-78435102348052055668440303/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_1 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3771420134045688281095980649211198516620846887861874519202247123890618908647250975225832105807363096429964951861542266644552590165745758660210910704858013064817679405670747397002582356313310910898798084635253471807363335064493235750712795764834433 (-15686757791254477249706523/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_2 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3771695580345015178100566928499851874561698150322966261939326922981809852466519409004105919098211334769976136602886649598107174660777125565518170550753255548772060042081413783139843534755881808899016359728269462232045925427007004069297544581058689 (-78439516133543392888215927/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_3 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3771611162240418214535148071889102241959294713460801537437844580283108306178686744725316468658498259228184283384684456516380718739281622776050722500499764054593125735710773552529013965448334733610428854308394627903129874819372085530754236575977601 (-78437760462709874972399271/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_4 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3756659155705008754788756723415181361936171580758159604169870152324949362628639419526923553940142835974934591055679098836971489832054148805060962958635546318283660236402753008480034324665129702430251819720627758662915955801675738072279349194223745 (-15625361102918857379550831/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_5 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3771666329641078004632922921031517377288526671483319133338758004015285481536409948473642360979818958605330562144457807967724003019152969587155809728051743100658586826411013676349527814595007569707964815612801805810188331853474395779030854800453761 (-15687781616193556773210831/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_6 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3770814178234100430811633113488006574290459761009217152241396783288146359643394307797083725826961322480380332281005952785159361920922545039442110383425719684980571769982906273653929367165413224448529299938173612809009461254694979218962210057900290 (-78421186178437621337313189/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_7 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3770447203017910263818088442113246284613060587724002140980098079580524203413201441610285805926066447165604642407079601905516509454443862264738291250728749886001780433681438321518097207036297269519403053033787926645473576106566102984842000695054594 (-78413555295646476878549271/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_8 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3771380959460895407830693480919949971258423063107633720643448551532081610916380222133939675112270196749843277552854708260951494043405177806570883082878562743646089712971978701909053984074355352015641737304325568187333951477446793378302571777118466 (-39216486582941536053224271/9028250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_9 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3771026486771766211110235948177328748220124722182383477566590091728879301811397601229526593831792817291649501652531100723218474088787871531113973884492092080731738066015994046235360058388917347850440979906994336660321871493324938626911194820661506 (-313702406238098746569/72226000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_10 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3770368541285146589943896859489526466957731642419092219814179425577693934486723698062568172595674194991196804276240558957900619071210060303032705582521174959606483771738164251215227539792978106709650573184929800347995494746915690006121020896010370 (-7841191858323909812684373/1805650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_11 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3770313530166075875653504547511173040052645794926838933847292801278812226433962536592018513605920380988339026396163696359829826489454566917306202169437032463143433538607469515565089155011205035825854713307533589275368930705439981335451369749369094 (-78410774454678094188756999/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_12 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3770838323739488232594515779810580979822551524770456431620560030411455616473633854363038074926273862807782881923295257635496271265562501773309934020438270427115702944699506414647071154134695692647437528455101934331244336231249907467045710179012738 (-78421689131488653702443001/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_13 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3770792637421850476720021578622914272697483446016999707865024269193578298448604409799079463523387435970961013798462143893807661961242309069092592485105452089185544062486105777513137287088280220244446494211911694364235579811027631907913025695797510 (-78420737844734056347414687/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_14 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3768550778038108687828209933512900030274729984560183332448249111854661407096546558899080653409036349228220358299897896558009256444868778958841590944198805585428619129234426294094301991088090560374356234065387147891683602221544860435343524548333831 (-15674822879539508721374169/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_15 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3770928862872959830398433682602589681857265763930175239262345547616533605614617148280703427973702268589801765351053487695163981155829669614148749390783210021541221813142102549940875952396705124370343978355504721227389266364488081913769346776715522 (-78423572196389929085077041/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_16 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3770683813342551311032225583988378030495783841815008571412763439231086978077598816189516723158127683823265034855044441161588246114583233770142100668456052979032890069827866503925435696622808209760051030705853363498929675623769783202233161825669382 (-78418473945374868603914541/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0381_17 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3767093087570446014107262233846535739136294790493543404040385057449545867963510130821082529547483814119816332493638828531786551228404905128770373755434299503111297727507640857407364769766254048556682153986580242187369241996281464290069528091054343 (-7834379829280747741475277/1805650000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0381 : ChartTree 141 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0381_0)
            (.leaf leaf_relativeHlawka330Band1Box0381_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0381_2)
            (.leaf leaf_relativeHlawka330Band1Box0381_3)))
        (.leaf leaf_relativeHlawka330Band1Box0381_4))
      (.leaf leaf_relativeHlawka330Band1Box0381_5))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0381_6)
              (.leaf leaf_relativeHlawka330Band1Box0381_7))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0381_8)
              (.leaf leaf_relativeHlawka330Band1Box0381_9)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0381_10)
              (.leaf leaf_relativeHlawka330Band1Box0381_11))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0381_12)
              (.leaf leaf_relativeHlawka330Band1Box0381_13))))
        (.leaf leaf_relativeHlawka330Band1Box0381_14))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0381_15)
          (.leaf leaf_relativeHlawka330Band1Box0381_16))
        (.leaf leaf_relativeHlawka330Band1Box0381_17)))

private def supportIndex_relativeHlawka330Band1Box0381 {n : ℕ} (start : ℕ) (h : start+n≤141)
    (j : Fin n) : Fin 141 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0381_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0381.support (supportIndex_relativeHlawka330Band1Box0381 0 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0381_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0381.support (supportIndex_relativeHlawka330Band1Box0381 64 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0381_through141 : ∀ j : Fin 13, ((model_relativeHlawka330Band1Box0381.support (supportIndex_relativeHlawka330Band1Box0381 128 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0381 : ∀ j, ((model_relativeHlawka330Band1Box0381.support j).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0381 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0381_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0381 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0381_through128 a
    rwa [hEq] at hValid
  by_cases ht141 : j.val<141
  · let a : Fin 13 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0381 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0381_through141 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0381_0_valid : leaf_relativeHlawka330Band1Box0381_0.Valid model_relativeHlawka330Band1Box0381 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0381_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_1_valid : leaf_relativeHlawka330Band1Box0381_1.Valid model_relativeHlawka330Band1Box0381 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0381_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_2_valid : leaf_relativeHlawka330Band1Box0381_2.Valid model_relativeHlawka330Band1Box0381 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0381_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_3_valid : leaf_relativeHlawka330Band1Box0381_3.Valid model_relativeHlawka330Band1Box0381 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0381_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_4_valid : leaf_relativeHlawka330Band1Box0381_4.Valid model_relativeHlawka330Band1Box0381 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0381_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_5_valid : leaf_relativeHlawka330Band1Box0381_5.Valid model_relativeHlawka330Band1Box0381 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0381_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_6_valid : leaf_relativeHlawka330Band1Box0381_6.Valid model_relativeHlawka330Band1Box0381 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0381_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_7_valid : leaf_relativeHlawka330Band1Box0381_7.Valid model_relativeHlawka330Band1Box0381 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0381_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_8_valid : leaf_relativeHlawka330Band1Box0381_8.Valid model_relativeHlawka330Band1Box0381 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0381_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_9_valid : leaf_relativeHlawka330Band1Box0381_9.Valid model_relativeHlawka330Band1Box0381 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0381_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_10_valid : leaf_relativeHlawka330Band1Box0381_10.Valid model_relativeHlawka330Band1Box0381 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0381_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_11_valid : leaf_relativeHlawka330Band1Box0381_11.Valid model_relativeHlawka330Band1Box0381 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0381_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_12_valid : leaf_relativeHlawka330Band1Box0381_12.Valid model_relativeHlawka330Band1Box0381 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0381_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_13_valid : leaf_relativeHlawka330Band1Box0381_13.Valid model_relativeHlawka330Band1Box0381 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0381_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_14_valid : leaf_relativeHlawka330Band1Box0381_14.Valid model_relativeHlawka330Band1Box0381 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0381_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_15_valid : leaf_relativeHlawka330Band1Box0381_15.Valid model_relativeHlawka330Band1Box0381 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0381_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_16_valid : leaf_relativeHlawka330Band1Box0381_16.Valid model_relativeHlawka330Band1Box0381 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0381_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0381_17_valid : leaf_relativeHlawka330Band1Box0381_17.Valid model_relativeHlawka330Band1Box0381 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0381) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0381_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0381 : tree_relativeHlawka330Band1Box0381.Valid model_relativeHlawka330Band1Box0381 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0381_0_valid,leaf_relativeHlawka330Band1Box0381_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0381_2_valid,leaf_relativeHlawka330Band1Box0381_3_valid⟩⟩,leaf_relativeHlawka330Band1Box0381_4_valid⟩,leaf_relativeHlawka330Band1Box0381_5_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0381_6_valid,leaf_relativeHlawka330Band1Box0381_7_valid⟩,⟨leaf_relativeHlawka330Band1Box0381_8_valid,leaf_relativeHlawka330Band1Box0381_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0381_10_valid,leaf_relativeHlawka330Band1Box0381_11_valid⟩,⟨leaf_relativeHlawka330Band1Box0381_12_valid,leaf_relativeHlawka330Band1Box0381_13_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0381_14_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0381_15_valid,leaf_relativeHlawka330Band1Box0381_16_valid⟩,leaf_relativeHlawka330Band1Box0381_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0381 (p : ℝ) (hpa : (539/160 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (276283817/225706250 : ℝ) (9811332849/4514125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0381.orders model_relativeHlawka330Band1Box0381.signs := by
    simpa only [model_relativeHlawka330Band1Box0381,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0381.orders model_relativeHlawka330Band1Box0381.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0381.orders model_relativeHlawka330Band1Box0381.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0381.caps j).Valid (539/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0380_10_valid
    · exact cap_relativeHlawka330Band1Box0380_1_valid
    · exact cap_relativeHlawka330Band1Box0380_7_valid
    · exact cap_relativeHlawka330Band1Box0380_9_valid
    · exact cap_relativeHlawka330Band1Box0380_11_valid
    · exact cap_relativeHlawka330Band1Box0380_13_valid
    · exact cap_relativeHlawka330Band1Box0381_6_valid
    · exact cap_relativeHlawka330Band1Box0380_12_valid
  have hExtra : model_relativeHlawka330Band1Box0381.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0381.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0381,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0381.signs i (model_relativeHlawka330Band1Box0381.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0381 p (539/160 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n128,support_relativeHlawka330Band1Box0381,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0381 valid_relativeHlawka330Band1Box0381
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (539/160 : ℝ)≤p) (hb : p≤(27/8 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (276283817/225706250 : ℝ) (9811332849/4514125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0380 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0381 p ha hb X h he ht

#print axioms solution
