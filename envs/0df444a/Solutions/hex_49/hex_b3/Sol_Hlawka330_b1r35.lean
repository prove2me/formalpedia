-- Prove2me | solution 1 for Hlawka330.b1r35
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:30:45.279319+00:00
-- url     : https://prove2.me/submissions/a17d2c76-4892-4bdb-ab39-fb55b91a9861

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
private def cap_relativeHlawka330Band1Box0350_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218599/100000000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0350_0_valid : cap_relativeHlawka330Band1Box0350_0.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0350_0) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0350_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995488916579/2000000000000:ℚ),(109229/50000000:ℚ),(252879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0350_1_valid : cap_relativeHlawka330Band1Box0350_1.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0350_1) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0350_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(218599/100000000:ℚ),(224163/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0350_2_valid : cap_relativeHlawka330Band1Box0350_2.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0350_2) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0350_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995488916579/2000000000000:ℚ),(252879/12500000:ℚ),(109229/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0350_3_valid : cap_relativeHlawka330Band1Box0350_3.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0350_3) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0350_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(224163/20000000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0350_4_valid : cap_relativeHlawka330Band1Box0350_4.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0350_4) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0350_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977444595063/10000000000000:ℚ),(252879/12500000:ℚ),(224019/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0350_5_valid : cap_relativeHlawka330Band1Box0350_5.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0350_5) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0350_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954919882563/10000000000000:ℚ),(2021733/100000000:ℚ),(2021733/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0350_6_valid : cap_relativeHlawka330Band1Box0350_6.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0350_6) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0350_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(224163/20000000:ℚ),(224163/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0350_7_valid : cap_relativeHlawka330Band1Box0350_7.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0350_7) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0350_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977444595063/10000000000000:ℚ),(224019/20000000:ℚ),(252879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0350_8_valid : cap_relativeHlawka330Band1Box0350_8.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0350_8) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0350 : ChartReplay 128 87 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n128 (by decide) (27/19:ℚ) 119244563130742803132988115684142160059972274842397576909570525506132907171442565073316333609577967964903869235667462697484849746980908491788326067830589165787481673410622100164028269551178939934497672669899422634907322098570901132356679139933717487771678326257016418147185074067511329517461352718678659344823166848384746969891307674535006661403371461392736721749877736865102503937390327803983157538259552564017671190491238794249654680382684741627465185803922818971170998044191395948164956906934127758169794966522029430046589105011395941308554526023329348798366535986815063435024705820747550058325106357245326618201781098510371481593708829944377703246371106968690378132099503617557188632552461929581694448329437575012831260569392339672611882686666407207787291962837098614070800017955892322778424606020577099470935780759723235097674178902894046974827064343594712383643003813736229488379521753341363776988506871986505988466797764060869535339377720313589534529269856411977545778722568181728474723815192300412289431195868730615696332160749971501820428965712001140877525916168942086190012677373674264949681452400230376334864619874646610344805000242143554611360608023806155021471762204080358935983843627696103526850975263148435611214256573455715477189563331594845185344067771063287421651798179379323837453799819506320009348679606359226079719121262422396322695271299874433774805610586545740463599413773680036463538291790065454220648158398030135774622699410356941414446308427352630449162039981636911870024741302053953832227870983875948535307474879616910528647328561514425217198456140461677048303668318951390928552627963442262395845390603835318645032011051791557001872417739682363391482888409316489919398078808024717030953535143625292077619301180041471059157061085347435696293715308965377237251379672922391646481502098917913714286086794043262480931220400994101835318743023200934204520146236784508530526644972342140406348101469648389164046321525613066768751219729888509612063605136640087428271173272995786249352074359315596027412466304317892056797516004002197361157331986758129106493555864952785997905516031364511544690616032039779058256639277928440477283730676100054186241118929028164421726941171959104844494561833234898945589520261272189512147730135152782315484 j.val
  caps := ![cap_relativeHlawka330Band1Box0350_0,cap_relativeHlawka330Band1Box0350_1,cap_relativeHlawka330Band1Box0350_2,cap_relativeHlawka330Band1Box0350_3,cap_relativeHlawka330Band1Box0350_4,cap_relativeHlawka330Band1Box0350_5,cap_relativeHlawka330Band1Box0350_6,cap_relativeHlawka330Band1Box0350_7,cap_relativeHlawka330Band1Box0350_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0350_0 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3758739654348860994588933096625784947228969553492024286962228869239156166696876410324290629631194633489107155699051370087272784807252081249756029331723757740380335969665136171701695050243296542494920697004022291390335127313231972491418604877238403 (-39012522511488986438078487/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0350_1 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3758739367832615825073949486146374374735090204213735641832215300938696810104629120626612421535776144557771761004603966036028315868951887311467397435747269894230689987308476257505958125223357394452432362601482713511101638581788765215181074178564225 (-39012519916839299246678487/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0350_2 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3760500088299935870449763620106385719505111786017821997826605761268757421088520005657304399030515682342145160593529002580677711376537528032817539346496107567663170401111471893756611951393779784272347376385705305357447571202778886009246904592429185 (-39030794458535892709691271/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0350_3 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3760205028661281035055978013335412620774246034383286217285609504301239537560633429433368662447268872431876544762044037543445134131645928688070643056817106863132587893375974166959813626810364121571787035813542287735549762739404779719314592389116033 (-9528254894232863745279/2200073242187500000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0350_4 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3760352558480608501831792039940401433086294168165792276185025615229279753008095633452774913906042980161167639138453309298452375988713204313611297064531239708513969062663981812511786181110035173730067831261540393715646571536431677861614460517965953 (-39029263639432088642015703/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0350_5 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3760121183589173381334870896521621870276142105715092305392045300590705916208651804028865915228342390948311431300203023337338033717999524447873156971842783733252357282373686173091077932472203806026845012662583401297631038579161034670934829937410177 (-195134308584475983529713/45057500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0350_6 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3760528792018314450255995707345398345124755125379400491795874700620456108993669721678351827785462488184650811703350200629888156723034236677408317684033521091270867063471352295185188776172235406482108320270516090406337823154766558070354173238112387 (-39031092924480465649991271/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0350_7 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3758484290233626798926292814435404426485328921778386158357352322231698983423040752365581127752616636007504272779778514253555999129496655036495340903235085577330619051652366387076631521103420380284172392198510865001814986253111711839867330238173315 (-3900987238184619041360973/901150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0350_8 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3759157264799651762108912649026784009853062472172925855205748515473381468691469762551298366958672565117493321553974888918323926079947847705126358191460071278780960746601210583688370156320840029203719404379160927232819413543511718265549547821748486 (-7803371389391687257545831/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0350_9 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3759076154655339118388417877464025645767869582920636697480934987026765823600273827147714992352563585778330683151602839254452783400055180032480469081021879711362029966975044529283308429007221428178850557974778825439355905887342894312809429488521478 (-39016016001415949454177819/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0350_10 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3759423073734369132364267501381919781008970717552878211312102899164926479357094636743846119587242488249426501493248324663745856307328709330505058920731903463703429664259622118764210111865709931801939452386472837365127382596209378779193928254378246 (-19509808086210468988576023/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0350_11 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3760255195051115486321483543030383740639959016180182835095732224400112551924113429776885824001372103996382381090660417602506782946366458078546778709975810071814877975032596326785567611445216034117363048424053600236607399325628023573331786338623619 (-39028252710282949101992649/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0350_12 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3759562424817243641621635534827521470318278090193734497088955772868793800291242089362364292193854752579163073828415354069822410214069526053015730707711380726200674852970965671232738934911889268800232854441088192048692391123121804124415705928323334 (-39021062995395613073271513/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0350_13 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3759612018174588085839390017916206506171401646832105842457909997158897104351084564441357274859550797551738287553512432212093738859269348638628269268540687036846213453262342139817947525472498488909380091728586684093065448940311177972765282789642502 (-4877697170929838008015023/1126437500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0350_14 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3757139825776666414020644180590753227847766794386771979077354551333297196039979407123947965563227525290455142526877950209307108464779464457531850425356689286309519804036269307897894897636839945501770934918261399447280981895260120659322152136626439 (-7799183564456006581214493/1802300000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0350 : ChartTree 87 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band1Box0350_0)
              (.leaf leaf_relativeHlawka330Band1Box0350_1))
            (.leaf leaf_relativeHlawka330Band1Box0350_2))
          (.leaf leaf_relativeHlawka330Band1Box0350_3))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band1Box0350_4)
          (.leaf leaf_relativeHlawka330Band1Box0350_5)))
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band1Box0350_6)
            (.leaf leaf_relativeHlawka330Band1Box0350_7))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0350_8)
              (.leaf leaf_relativeHlawka330Band1Box0350_9))
            (.leaf leaf_relativeHlawka330Band1Box0350_10)))
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0350_11)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0350_12)
            (.leaf leaf_relativeHlawka330Band1Box0350_13)))))
    (.leaf leaf_relativeHlawka330Band1Box0350_14)

private def supportIndex_relativeHlawka330Band1Box0350 {n : ℕ} (start : ℕ) (h : start+n≤87)
    (j : Fin n) : Fin 87 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0350_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0350.support (supportIndex_relativeHlawka330Band1Box0350 0 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0350_through87 : ∀ j : Fin 23, ((model_relativeHlawka330Band1Box0350.support (supportIndex_relativeHlawka330Band1Box0350 64 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0350 : ∀ j, ((model_relativeHlawka330Band1Box0350.support j).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0350 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0350_through64 a
    rwa [hEq] at hValid
  by_cases ht87 : j.val<87
  · let a : Fin 23 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0350 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0350_through87 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0350_0_valid : leaf_relativeHlawka330Band1Box0350_0.Valid model_relativeHlawka330Band1Box0350 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0350) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0350_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0350_1_valid : leaf_relativeHlawka330Band1Box0350_1.Valid model_relativeHlawka330Band1Box0350 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0350) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0350_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0350_2_valid : leaf_relativeHlawka330Band1Box0350_2.Valid model_relativeHlawka330Band1Box0350 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0350) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0350_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0350_3_valid : leaf_relativeHlawka330Band1Box0350_3.Valid model_relativeHlawka330Band1Box0350 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0350) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0350_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0350_4_valid : leaf_relativeHlawka330Band1Box0350_4.Valid model_relativeHlawka330Band1Box0350 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0350) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0350_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0350_5_valid : leaf_relativeHlawka330Band1Box0350_5.Valid model_relativeHlawka330Band1Box0350 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0350) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0350_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0350_6_valid : leaf_relativeHlawka330Band1Box0350_6.Valid model_relativeHlawka330Band1Box0350 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0350) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band1Box0350_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0350_7_valid : leaf_relativeHlawka330Band1Box0350_7.Valid model_relativeHlawka330Band1Box0350 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0350) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0350_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0350_8_valid : leaf_relativeHlawka330Band1Box0350_8.Valid model_relativeHlawka330Band1Box0350 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0350) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band1Box0350_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0350_9_valid : leaf_relativeHlawka330Band1Box0350_9.Valid model_relativeHlawka330Band1Box0350 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0350) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0350_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0350_10_valid : leaf_relativeHlawka330Band1Box0350_10.Valid model_relativeHlawka330Band1Box0350 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0350) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka330Band1Box0350_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0350_11_valid : leaf_relativeHlawka330Band1Box0350_11.Valid model_relativeHlawka330Band1Box0350 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0350) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0350_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0350_12_valid : leaf_relativeHlawka330Band1Box0350_12.Valid model_relativeHlawka330Band1Box0350 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0350) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0350_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0350_13_valid : leaf_relativeHlawka330Band1Box0350_13.Valid model_relativeHlawka330Band1Box0350 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0350) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0350_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0350_14_valid : leaf_relativeHlawka330Band1Box0350_14.Valid model_relativeHlawka330Band1Box0350 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0350) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band1Box0350_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0350 : tree_relativeHlawka330Band1Box0350.Valid model_relativeHlawka330Band1Box0350 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0350_0_valid,leaf_relativeHlawka330Band1Box0350_1_valid⟩,leaf_relativeHlawka330Band1Box0350_2_valid⟩,leaf_relativeHlawka330Band1Box0350_3_valid⟩,⟨leaf_relativeHlawka330Band1Box0350_4_valid,leaf_relativeHlawka330Band1Box0350_5_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0350_6_valid,leaf_relativeHlawka330Band1Box0350_7_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0350_8_valid,leaf_relativeHlawka330Band1Box0350_9_valid⟩,leaf_relativeHlawka330Band1Box0350_10_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0350_11_valid,⟨leaf_relativeHlawka330Band1Box0350_12_valid,leaf_relativeHlawka330Band1Box0350_13_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0350_14_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0350 (p : ℝ) (hpa : (269/80 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0350.orders model_relativeHlawka330Band1Box0350.signs := by
    simpa only [model_relativeHlawka330Band1Box0350,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0350.orders model_relativeHlawka330Band1Box0350.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0350.orders model_relativeHlawka330Band1Box0350.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0350.caps j).Valid (269/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0350_0_valid
    · exact cap_relativeHlawka330Band1Box0350_1_valid
    · exact cap_relativeHlawka330Band1Box0350_2_valid
    · exact cap_relativeHlawka330Band1Box0350_3_valid
    · exact cap_relativeHlawka330Band1Box0350_4_valid
    · exact cap_relativeHlawka330Band1Box0350_5_valid
    · exact cap_relativeHlawka330Band1Box0350_6_valid
    · exact cap_relativeHlawka330Band1Box0350_7_valid
    · exact cap_relativeHlawka330Band1Box0350_8_valid
  have hExtra : model_relativeHlawka330Band1Box0350.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0350.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0350,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0350.signs i (model_relativeHlawka330Band1Box0350.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0350 p (269/80 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n128,support_relativeHlawka330Band1Box0350,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0350 valid_relativeHlawka330Band1Box0350
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (269/80 : ℝ)≤p) (hb : p≤(27/8 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0350 p ha hb X h he ht

#print axioms solution
