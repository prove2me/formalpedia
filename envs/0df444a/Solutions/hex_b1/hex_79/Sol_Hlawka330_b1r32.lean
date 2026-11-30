-- Prove2me | solution 1 for Hlawka330.b1r32
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:28:03.58307+00:00
-- url     : https://prove2.me/submissions/8eec22ca-6472-48c1-acbb-0249a558deb3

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (269/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2289257643269/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (314988357791/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12289257643269/10000000000000 : ℝ) ^ (269/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12289257643269/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(269/80:ℚ)) ⟨12289257643269, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (433256232257/312500000000 : ℝ) ^ (269/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(433256232257/312500000000:ℚ)) (y:=(3:ℚ)) (p:=(269/80:ℚ)) ⟨433256232257, 312500000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (269/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(137637007/112643750:ℚ),(4906074279/2252875000:ℚ),(720403/1000000:ℚ),(2289257643269/10000000000000:ℚ),(314988357791/2000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0320_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218599/100000000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0320_0_valid : cap_relativeHlawka330Band1Box0320_0.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0320_0) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0320_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995488916579/2000000000000:ℚ),(109229/50000000:ℚ),(252879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0320_1_valid : cap_relativeHlawka330Band1Box0320_1.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0320_1) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0320_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(218599/100000000:ℚ),(224163/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0320_2_valid : cap_relativeHlawka330Band1Box0320_2.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0320_2) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0320_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995488916579/2000000000000:ℚ),(252879/12500000:ℚ),(109229/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0320_3_valid : cap_relativeHlawka330Band1Box0320_3.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0320_3) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0320_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(224163/20000000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0320_4_valid : cap_relativeHlawka330Band1Box0320_4.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0320_4) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0320_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977444595063/10000000000000:ℚ),(252879/12500000:ℚ),(224019/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0320_5_valid : cap_relativeHlawka330Band1Box0320_5.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0320_5) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0320_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(224163/20000000:ℚ),(224163/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0320_6_valid : cap_relativeHlawka330Band1Box0320_6.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0320_6) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0320_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977444595063/10000000000000:ℚ),(224019/20000000:ℚ),(252879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0320_7_valid : cap_relativeHlawka330Band1Box0320_7.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0320_7) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0320_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954919882563/10000000000000:ℚ),(2021733/100000000:ℚ),(2021733/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0320_8_valid : cap_relativeHlawka330Band1Box0320_8.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0320_8) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0320 : ChartReplay 128 111 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n128 (by decide) (27/19:ℚ) 249968727415286781416381456535564969255010421286948012565410321063443098032653407924278147877856919477762386826109811395739074016130569542169735060470009236202165555771767958848328379296058787943852426498779872583369130371876766278113836162958856653960823292480165540773297514720812298591079413247808327954378973435488501262712753195838464365302408228825541772272797681604212367732090523607137337863745819949455160750628651493636758131821475336578029742628991077295782803593193420702927477943562935721688540597438068504651994416080865915340341145461741489225546844142842888490788322547377449667003727064211462310645885005072441135827761894929726635340696888445083398656084849705015334564822773285373704663371450929953178541998945744934264876374758271451849714808858569752468863235743666299068014415772204632204303171043712116439005407797254763492169364051100661940854768320565739638429238872027748869490899599942435791293352698363134081355091979311889108811656218819828247707582086128570531641848539839770430824216169589139954272705873846373165735616862539228365798177677061086186453343532827930646113100784246639221740640931958741378917852693410308426401781428193763594763994765376042969855921970128173671486694977986256994148761764490315897615040674573153851770978462130327408386556188017904900081361362631195278282230911754036963862092334853874643023907960248899460712838500498303142044574697677725303474995308367352242811369554393868661279789932348281928712070454945662214408261201107360885985916792770202244604091138694404809178712604154186047663923209697992342756223394875180238831533206776758951685739798124293596598965095310950585465171438529553775066281087825768255623178741392391493031452733681985015567150129300145310866116475877899782911871309672927491929370783990852167955665973290402014195783328129819638865639639805510778161493047562625449015248967811142254766939348165418212653806409020725579455080383968429408319974289011674886804368374742265332301897797402686962508452649682964399596397369273746535306904550161850364140236646065731876407469161445838246474178417343148282068789184449357583108402141402686191710932255835030754327363909924785450692894849240830145679209126017901158404958754179207972724487798306408511180932352385852707619627312087321724591551151642569590922277046920177828650863939128239201343808175048147001567808760316649470674018485552096334976070441842894914765890858494456004754851892983441499040039728308905594519937279519240266902266823381304869881774273224005687055469076563456412891266887223638049810821064389797085228643407385877688570307879770383219316422374178424181486536171194039833734131587878624671422953039377792020246898691172671691572294116051837293490340980540363527711507540213361459740786960930809079224205042039808625352736035379134388055954280648835817828386298732411753576195293386743531711145724711733673799676802268 j.val
  caps := ![cap_relativeHlawka330Band1Box0320_0,cap_relativeHlawka330Band1Box0320_1,cap_relativeHlawka330Band1Box0320_2,cap_relativeHlawka330Band1Box0320_3,cap_relativeHlawka330Band1Box0320_4,cap_relativeHlawka330Band1Box0320_5,cap_relativeHlawka330Band1Box0320_6,cap_relativeHlawka330Band1Box0320_7,cap_relativeHlawka330Band1Box0320_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0320_0 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3758928208085109655983116198370422652591374474301047433727561107926591265365897432822543578092070505748251371877885376008263426099228896965831433341955235455174490416419183962540078507213762665329475492758106919655272793907711610199172003392872577 (-19507240003510134502253487/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_1 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3758745436767627333498024341763977960424863550722830262202317552897256620560177789885813984218709996593038195514697576449067177177369051901531578040632174533750610296148206254386609472433075653094441722625223761600350576548697933291067168463904897 (-39012583147386785818328487/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_2 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3760447134888443149488312834961813738016147552170195024841158086443361697079263982283076878864473476254492352446820648864862328151992382997936348174187549973060758434555501469495040176470234972308713233129735155010092384669015327382615555813007489 (-2439390295901729571463821/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_3 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3760205002614349884478588832848966102474406989338604222376125916840817078978661994633795745534614648872396513099032774439201069908545431737524376938372973270962043738443810991883900900276353942558336950782790817487075806765359500306431774692724865 (-39027732169491789644192649/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_4 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3760341827144880842421876174074245277334577430186106267853422003330375325835744173244520707043461369841449601494776016823003491819728666403777171139610568281061263916867894091218519091605282899849485549912475624111277894804575907206731026830286977 (-39029152084968330475509681/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_5 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3760078987560340678104153861697561127035984385893835336688212295019061520014607731149554902948782262259672323492957220116788918849865711931845151659083733905886647411662244343042680049729950407522795379561795263438295137523603972175140959286878337 (-1219575760593572991086337/281609375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_6 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3753099790438282918088256471588551083356707619798868893143839441278602633868274466540358364324181798406295167537912467121719040914976748311047413050922610297254579643023322099031264531476436195930829240650476069237633652621601351013129073723560065 (-2434624091887933761332049/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_7 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3759572921730588810687376315131285094623705599759815781956898790242427536842286241998281078934101134892624299239417953948390853855849578538368141211025474178175630164635663614941484530425636518911060553412144417400526859509815319416570665232650499 (-609705809548545782714193/140804687500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_8 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3758393594818567428745084023489642750697351956440997250739203024031251742663598343913229925140131844666806771630263563345090942373079827815270982181801245583693049086488626844386241377327340873306552915634690051177746721712853845830967992401678595 (-39008930896060403081738217/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_9 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3760475213480469181867431592439918261225526443568512969433869814468649448579533754084320376367897259416611488432963394448508495911207356769868452270985316733113683530621190304310830104516309604479893910627065092186423511109126518198438998965637379 (-19515268553354046682336257/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_10 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3759299116387938898976760280989669635158305801379285597202889685714003980761352217096034189402341697324670380638291177231647485060174643980960987900861453186896430771742501720443657112859464079473765479865921969019862140715429709181103578800345352 (-39018329688093475383471513/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_11 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3758088611299057645423191653583714737936519645121962048305951868152875583209739840594315960074711495449830612949321769031672032844631708787334866737215295790766635344385502324002134210111865638077947093773105456325227857737935091145292806388809858 (-19502882676610740913201023/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_12 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3760538429382924639341957580611875484261207318417949832619268632129811923305841678474529807259178281249104418741537694665783452959572410436067082850616021016399930180971065741606550916733341894540348580013334592588640862383726911560973913885659400 (-39031192997661074431472181/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_13 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3760299058083557031303058406474629218479342188857893248860329470822285310481957851198502232792746031393736460522260910314042732548798244900691628632233093408203319998856351486484786212801951307266145346151606876056603890278625522209344319012622595 (-19514354025579282683040597/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_14 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3759540779817268359933788056646283231709548425958827199072788810228127989739730193714517440323674733600180782052732091896699691727979126000936888241228062713648699278324445727764758513354051977094123485228751723917301088211842870205350704631402755 (-19510418689600627471069773/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_15 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3759908927145371220536553145557755137959511898936875776820481104834194001262078915104458687958317471361844589639510471401544600546656101931757908682052081470329581557243544328938973540043160393382740817966128941941887924297456274268649756212285570 (-39024658675216874489510349/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_16 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3759743711459637715205432578445428199348953757240372589603311643614452414207660977957599788614909583508988108978036784567507111096266391520732967389086286413077946024519774601396505235288301548728978881448574134345602926646902355440617727235346696 (-39022944982759147408361727/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0320_17 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3758567145522341759663231271543308736411073212390693152235416344645876722254172196840871519287365329543321841158142207478133602518339447991266505218611339256900300117896423427315901102631197841718788519973859974665406824648948800640883231264493829 (-1219085367237086166817587/281609375000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0320 : ChartTree 111 9 :=
  .split 0 false
    (.split 2 true
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band1Box0320_0)
              (.leaf leaf_relativeHlawka330Band1Box0320_1))
            (.leaf leaf_relativeHlawka330Band1Box0320_2))
          (.leaf leaf_relativeHlawka330Band1Box0320_3))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band1Box0320_4)
          (.leaf leaf_relativeHlawka330Band1Box0320_5)))
      (.leaf leaf_relativeHlawka330Band1Box0320_6))
    (.split 2 true
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band1Box0320_7)
              (.leaf leaf_relativeHlawka330Band1Box0320_8))
            (.leaf leaf_relativeHlawka330Band1Box0320_9))
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band1Box0320_10)
              (.leaf leaf_relativeHlawka330Band1Box0320_11))
            (.leaf leaf_relativeHlawka330Band1Box0320_12)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0320_13)
            (.leaf leaf_relativeHlawka330Band1Box0320_14))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0320_15)
            (.leaf leaf_relativeHlawka330Band1Box0320_16))))
      (.leaf leaf_relativeHlawka330Band1Box0320_17))

private def supportIndex_relativeHlawka330Band1Box0320 {n : ℕ} (start : ℕ) (h : start+n≤111)
    (j : Fin n) : Fin 111 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0320_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0320.support (supportIndex_relativeHlawka330Band1Box0320 0 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0320_through111 : ∀ j : Fin 47, ((model_relativeHlawka330Band1Box0320.support (supportIndex_relativeHlawka330Band1Box0320 64 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0320 : ∀ j, ((model_relativeHlawka330Band1Box0320.support j).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0320 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0320_through64 a
    rwa [hEq] at hValid
  by_cases ht111 : j.val<111
  · let a : Fin 47 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0320 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0320_through111 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0320_0_valid : leaf_relativeHlawka330Band1Box0320_0.Valid model_relativeHlawka330Band1Box0320 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0320_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_1_valid : leaf_relativeHlawka330Band1Box0320_1.Valid model_relativeHlawka330Band1Box0320 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0320_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_2_valid : leaf_relativeHlawka330Band1Box0320_2.Valid model_relativeHlawka330Band1Box0320 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0320_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_3_valid : leaf_relativeHlawka330Band1Box0320_3.Valid model_relativeHlawka330Band1Box0320 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0320_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_4_valid : leaf_relativeHlawka330Band1Box0320_4.Valid model_relativeHlawka330Band1Box0320 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0320_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_5_valid : leaf_relativeHlawka330Band1Box0320_5.Valid model_relativeHlawka330Band1Box0320 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0320_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_6_valid : leaf_relativeHlawka330Band1Box0320_6.Valid model_relativeHlawka330Band1Box0320 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0320_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_7_valid : leaf_relativeHlawka330Band1Box0320_7.Valid model_relativeHlawka330Band1Box0320 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band1Box0320_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_8_valid : leaf_relativeHlawka330Band1Box0320_8.Valid model_relativeHlawka330Band1Box0320 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0320_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_9_valid : leaf_relativeHlawka330Band1Box0320_9.Valid model_relativeHlawka330Band1Box0320 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0320_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_10_valid : leaf_relativeHlawka330Band1Box0320_10.Valid model_relativeHlawka330Band1Box0320 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band1Box0320_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_11_valid : leaf_relativeHlawka330Band1Box0320_11.Valid model_relativeHlawka330Band1Box0320 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0320_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_12_valid : leaf_relativeHlawka330Band1Box0320_12.Valid model_relativeHlawka330Band1Box0320 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0320_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_13_valid : leaf_relativeHlawka330Band1Box0320_13.Valid model_relativeHlawka330Band1Box0320 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band1Box0320_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_14_valid : leaf_relativeHlawka330Band1Box0320_14.Valid model_relativeHlawka330Band1Box0320 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0320_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_15_valid : leaf_relativeHlawka330Band1Box0320_15.Valid model_relativeHlawka330Band1Box0320 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0320_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_16_valid : leaf_relativeHlawka330Band1Box0320_16.Valid model_relativeHlawka330Band1Box0320 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0320_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0320_17_valid : leaf_relativeHlawka330Band1Box0320_17.Valid model_relativeHlawka330Band1Box0320 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0320) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0320_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0320 : tree_relativeHlawka330Band1Box0320.Valid model_relativeHlawka330Band1Box0320 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0320_0_valid,leaf_relativeHlawka330Band1Box0320_1_valid⟩,leaf_relativeHlawka330Band1Box0320_2_valid⟩,leaf_relativeHlawka330Band1Box0320_3_valid⟩,⟨leaf_relativeHlawka330Band1Box0320_4_valid,leaf_relativeHlawka330Band1Box0320_5_valid⟩⟩,leaf_relativeHlawka330Band1Box0320_6_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0320_7_valid,leaf_relativeHlawka330Band1Box0320_8_valid⟩,leaf_relativeHlawka330Band1Box0320_9_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0320_10_valid,leaf_relativeHlawka330Band1Box0320_11_valid⟩,leaf_relativeHlawka330Band1Box0320_12_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0320_13_valid,leaf_relativeHlawka330Band1Box0320_14_valid⟩,⟨leaf_relativeHlawka330Band1Box0320_15_valid,leaf_relativeHlawka330Band1Box0320_16_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0320_17_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0320 (p : ℝ) (hpa : (269/80 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0320.orders model_relativeHlawka330Band1Box0320.signs := by
    simpa only [model_relativeHlawka330Band1Box0320,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0320.orders model_relativeHlawka330Band1Box0320.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0320.orders model_relativeHlawka330Band1Box0320.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0320.caps j).Valid (269/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0320_0_valid
    · exact cap_relativeHlawka330Band1Box0320_1_valid
    · exact cap_relativeHlawka330Band1Box0320_2_valid
    · exact cap_relativeHlawka330Band1Box0320_3_valid
    · exact cap_relativeHlawka330Band1Box0320_4_valid
    · exact cap_relativeHlawka330Band1Box0320_5_valid
    · exact cap_relativeHlawka330Band1Box0320_6_valid
    · exact cap_relativeHlawka330Band1Box0320_7_valid
    · exact cap_relativeHlawka330Band1Box0320_8_valid
  have hExtra : model_relativeHlawka330Band1Box0320.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0320.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0320,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0320.signs i (model_relativeHlawka330Band1Box0320.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0320 p (269/80 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n128,support_relativeHlawka330Band1Box0320,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0320 valid_relativeHlawka330Band1Box0320
private def model_relativeHlawka330Band1Box0321 : ChartReplay 128 42 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n128 (by decide) (27/19:ℚ) 11406297449465039694887630059795010933772112430209852885737493477690223786320761414194668485147565527708310828618790918585089027514400092682102503016775162505051393837849741281593422592494217165600919234367284651818703469020982973163068482943311709788157491785616098157919706060678405070930358345841648647881802533799420098586197350719899446732921971303272724382890257736690908655654348261261407435184481933936601115109309626069770052745226868490653300676629858864891615675123521558607203113524897321297108900269800540525974995120811046066986834864256242071519755240101898275388156896916075645315357554034805526175426235571270993489798680970986078605466852093238966742002197827011072537351846572683100925720673454199321486877805269021417879067957827403337156326824555221409656417736424394106369518533501688896558382419258775181221764593774449845118626443022616485592445404704751797758587950743613833492451747863127836530615885460661436274621898226292992834530490115519431443225592564659542146462329728521669821558333660052429398684765933821598670596478137285280696468670008138286665018772 j.val
  caps := ![cap_relativeHlawka330Band1Box0320_2,cap_relativeHlawka330Band1Box0320_4,cap_relativeHlawka330Band1Box0320_5,cap_relativeHlawka330Band1Box0320_6,cap_relativeHlawka330Band1Box0320_7,cap_relativeHlawka330Band1Box0320_3,cap_relativeHlawka330Band1Box0320_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0321_0 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3760266056621500712784744276261746348320971154572102954980415062614396895785395929608672823016430919265416935123956212334308198219754655166573727593356197843257934938669301134204192706540059695272402185791645051654502443827024649242844538559942912 (-1219636435219971967144549/281609375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0321_1 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3752713931196842412099893854012034002747354751041378076268976685512086041942453780636775928781609073498180157994237068252301387978273861244337143343050578475765720383402287977339007798974152219086848359700771950735097810198024942364522822780821632 (-38949980583561549418635249/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0321_2 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3758777917291056731878039114894327251200543919024663311021848778360913266938359896479168949292981790305135216870866790718360185929142370262601581545055900318644975204907917875869023937575461502590281774397289263399349744034480372813224032764055811 (-2438307524040604713850799/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0321_3 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3758472334692124653548086038005626784163849077499715585731536138328854286894093578150462742525113374188513639731674796755707519438208964510145129037184917322738357686370314446794892894623637884442948356850611162551403004303952789621783514111693056 (-39009747877659079030892649/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0321_4 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3760215499527694957140450575035103927291155740863482906036331752193245675145954341339678481666645211534214069917714891009397845769718996488759560117086790455959051123444486906492843832172827881569741543724743383168735162496803306191489350077141248 (-381131258505241773/88002929687500000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0321_5 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3757973327580776374200703274344489770074752773154606161406233194757319947441835616745999935285571975717210147935914147921169981569086239249762904447725527111564583492467980189771694511895265427629972993615428268775341950814111195733800561637847168 (-7800913834269903489294493/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0321_6 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3760094641766098894262339197809604645501965158344173083672983310653843049236739881215213770064373495925585390262041656923993852381402215128590729272736840787499174091856855335028611300670177900791238822691513561713622820602879691733473946526699776 (-39026586759251936560853103/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0321_7 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3756282673358865113316840898691599239027237888108421075829374075077538652826385056726537255467894330041951015400462893648332241489109524877788006244707642667197960857994240789501213746108503768891063459219055231724412662165691164314353634682470528 (-38987021060282498183459681/9011500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0321 : ChartTree 42 7 :=
  .split 2 false
    (.split 1 true
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0321_0)
        (.leaf leaf_relativeHlawka330Band1Box0321_1))
      (.leaf leaf_relativeHlawka330Band1Box0321_2))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0321_3)
          (.leaf leaf_relativeHlawka330Band1Box0321_4))
        (.leaf leaf_relativeHlawka330Band1Box0321_5))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0321_6)
        (.leaf leaf_relativeHlawka330Band1Box0321_7)))

private theorem support_relativeHlawka330Band1Box0321 : ∀ j, ((model_relativeHlawka330Band1Box0321.support j).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band1Box0321_0_valid : leaf_relativeHlawka330Band1Box0321_0.Valid model_relativeHlawka330Band1Box0321 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0321) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0321_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0321_1_valid : leaf_relativeHlawka330Band1Box0321_1.Valid model_relativeHlawka330Band1Box0321 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0321) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0321_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0321_2_valid : leaf_relativeHlawka330Band1Box0321_2.Valid model_relativeHlawka330Band1Box0321 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0321) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0321_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0321_3_valid : leaf_relativeHlawka330Band1Box0321_3.Valid model_relativeHlawka330Band1Box0321 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0321) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0321_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0321_4_valid : leaf_relativeHlawka330Band1Box0321_4.Valid model_relativeHlawka330Band1Box0321 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0321) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0321_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0321_5_valid : leaf_relativeHlawka330Band1Box0321_5.Valid model_relativeHlawka330Band1Box0321 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0321) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0321_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0321_6_valid : leaf_relativeHlawka330Band1Box0321_6.Valid model_relativeHlawka330Band1Box0321 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0321) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0321_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0321_7_valid : leaf_relativeHlawka330Band1Box0321_7.Valid model_relativeHlawka330Band1Box0321 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0321) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0321_7 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0321 : tree_relativeHlawka330Band1Box0321.Valid model_relativeHlawka330Band1Box0321 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band1Box0321_0_valid,leaf_relativeHlawka330Band1Box0321_1_valid⟩,leaf_relativeHlawka330Band1Box0321_2_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0321_3_valid,leaf_relativeHlawka330Band1Box0321_4_valid⟩,leaf_relativeHlawka330Band1Box0321_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0321_6_valid,leaf_relativeHlawka330Band1Box0321_7_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0321 (p : ℝ) (hpa : (269/80 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0321.orders model_relativeHlawka330Band1Box0321.signs := by
    simpa only [model_relativeHlawka330Band1Box0321,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0321.orders model_relativeHlawka330Band1Box0321.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0321.orders model_relativeHlawka330Band1Box0321.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0321.caps j).Valid (269/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0320_2_valid
    · exact cap_relativeHlawka330Band1Box0320_4_valid
    · exact cap_relativeHlawka330Band1Box0320_5_valid
    · exact cap_relativeHlawka330Band1Box0320_6_valid
    · exact cap_relativeHlawka330Band1Box0320_7_valid
    · exact cap_relativeHlawka330Band1Box0320_3_valid
    · exact cap_relativeHlawka330Band1Box0320_8_valid
  have hExtra : model_relativeHlawka330Band1Box0321.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0321.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0321,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0321.signs i (model_relativeHlawka330Band1Box0321.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0321 p (269/80 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n128,support_relativeHlawka330Band1Box0321,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0321 valid_relativeHlawka330Band1Box0321
private def model_relativeHlawka330Band1Box0322 : ChartReplay 128 46 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n128 (by decide) (27/19:ℚ) 207156647839340375294891431861979128217767084330208396739261774031863266209571705717724985812348069797859955633679315446325118188668754239782763547102995472328362106147743723629393781057325083518061675082014930775704290629364919071310582053774747244907323097250603834829225827005134980266448374487403755721485109198449796691553213838954519828876808545966788580235144295743942484041418117825207877991547680613311085501928282079223150840425724198676336675111074415025861908468107389763389971784814614432753519251572597536958602971997034719308030058273332929121445815814727984315367152289762503989014419069797528787037835302030340441135323138100067170655190269713398753463777414016788671166032617109645369404313067744247801371714747647648414846712710418377335026343258296909509821069738929339834983913916456523845236414781836104357575640489986477406697368261673785493121682412698023822014034081509052332258674160812571072754499877390958865842870743459574743770348997669776392552726269749955660816647739114715567472251601466379689896487860722347052992506041719173552810264441173902929145101004721028954215932210696418756770405852804212519641984455260012574223270430514917817336560689872263610220 j.val
  caps := ![cap_relativeHlawka330Band1Box0320_2,cap_relativeHlawka330Band1Box0320_6,cap_relativeHlawka330Band1Box0320_3,cap_relativeHlawka330Band1Box0320_0,cap_relativeHlawka330Band1Box0320_1,cap_relativeHlawka330Band1Box0320_8,cap_relativeHlawka330Band1Box0320_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0322_0 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3760269025971677854594850702445802006266488730076503156256431428791364682965060424496360524954141346599632707633204948763203851948436997668925227739418335611431172537882887739849827909697999561688297272831326498079495378753911135107896305165996161 (-2439274763312948050700799/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0322_1 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3759675963391122124373683505424473614400742917830328558913173553759446465007874389255942198079068344611235098295589249184752833261858099300152086159304567941509659097435369329956455695771752955399403499634625962350001946564179379147721941759447298 (-39022240627793029375028487/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0322_2 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3757439521769106779253288720793783317636452314359291134315415906796753124707327958759500697160307694587436147959070960812955105338427354090986132285845922360832890431505542857498098012401674043503492219707122010038749046334429124798911686644445313 (-3899902878502584428945973/901150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0322_3 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3760266994311030387903655415660591818883107222060690077072242958723246676337673850222678793638746882614872259245358062416996150594067682029512920023995660625448412422078020952262787953292458063667341173473769348969278743218232281394308320632131845 (-39028375025423996264647749/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0322_4 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3759113974799700529085278062725604500194753011384623835090818957228855225998903396224599085804702712568998197715999556883826305040647116234797896519561285021809272648257656213564780816914484154650503068872844075243004347792803404158678508493873281 (-19508203910076741118691073/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0322_5 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3760356257144864468650845435084907651226315591265693579110459832653145262715955211689154512541704018575822402423831858057050710402477848782447908771720865961891758876550107059888958445688794240316936551210934758016200734231480102128705321927332098 (-7805860358277941533475973/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0322_6 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3759728578192506923187938296770468083179424592614384432739180071191109355854879241103206564732204996774657727912701644294002995920800783855192911097170211143558527157626378515283509039871339692318009514239941992374477450102341267219036117366362373 (-7804557392554324975116993/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0322_7 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3759087589258214797816951535335595225023699921012099920520159594887083601795558416285193398722290886800605131983631469470373959835924273729132336249378618695342062681012409409920171699754933258045179709749903799950450395430488404040115530211086466 (-39016133988064510605479043/9011500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0322 : ChartTree 46 7 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band1Box0322_0)
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0322_1)
            (.leaf leaf_relativeHlawka330Band1Box0322_2))
          (.leaf leaf_relativeHlawka330Band1Box0322_3))
        (.leaf leaf_relativeHlawka330Band1Box0322_4))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0322_5)
          (.leaf leaf_relativeHlawka330Band1Box0322_6))
        (.leaf leaf_relativeHlawka330Band1Box0322_7)))

private theorem support_relativeHlawka330Band1Box0322 : ∀ j, ((model_relativeHlawka330Band1Box0322.support j).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band1Box0322_0_valid : leaf_relativeHlawka330Band1Box0322_0.Valid model_relativeHlawka330Band1Box0322 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0322) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band1Box0322_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0322_1_valid : leaf_relativeHlawka330Band1Box0322_1.Valid model_relativeHlawka330Band1Box0322 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0322) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band1Box0322_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0322_2_valid : leaf_relativeHlawka330Band1Box0322_2.Valid model_relativeHlawka330Band1Box0322 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0322) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0322_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0322_3_valid : leaf_relativeHlawka330Band1Box0322_3.Valid model_relativeHlawka330Band1Box0322 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0322) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0322_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0322_4_valid : leaf_relativeHlawka330Band1Box0322_4.Valid model_relativeHlawka330Band1Box0322 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0322) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0322_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0322_5_valid : leaf_relativeHlawka330Band1Box0322_5.Valid model_relativeHlawka330Band1Box0322 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0322) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0322_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0322_6_valid : leaf_relativeHlawka330Band1Box0322_6.Valid model_relativeHlawka330Band1Box0322 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0322) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0322_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0322_7_valid : leaf_relativeHlawka330Band1Box0322_7.Valid model_relativeHlawka330Band1Box0322 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0322) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0322_7 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0322 : tree_relativeHlawka330Band1Box0322.Valid model_relativeHlawka330Band1Box0322 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band1Box0322_0_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0322_1_valid,leaf_relativeHlawka330Band1Box0322_2_valid⟩,leaf_relativeHlawka330Band1Box0322_3_valid⟩,leaf_relativeHlawka330Band1Box0322_4_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0322_5_valid,leaf_relativeHlawka330Band1Box0322_6_valid⟩,leaf_relativeHlawka330Band1Box0322_7_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0322 (p : ℝ) (hpa : (269/80 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0322.orders model_relativeHlawka330Band1Box0322.signs := by
    simpa only [model_relativeHlawka330Band1Box0322,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0322.orders model_relativeHlawka330Band1Box0322.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0322.orders model_relativeHlawka330Band1Box0322.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0322.caps j).Valid (269/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0320_2_valid
    · exact cap_relativeHlawka330Band1Box0320_6_valid
    · exact cap_relativeHlawka330Band1Box0320_3_valid
    · exact cap_relativeHlawka330Band1Box0320_0_valid
    · exact cap_relativeHlawka330Band1Box0320_1_valid
    · exact cap_relativeHlawka330Band1Box0320_8_valid
    · exact cap_relativeHlawka330Band1Box0320_5_valid
  have hExtra : model_relativeHlawka330Band1Box0322.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0322.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0322,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0322.signs i (model_relativeHlawka330Band1Box0322.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0322 p (269/80 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n128,support_relativeHlawka330Band1Box0322,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0322 valid_relativeHlawka330Band1Box0322
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (269/80 : ℝ)≤p) (hb : p≤(27/8 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0320 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0321 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0322 p ha hb X h he ht

#print axioms solution
