-- Prove2me | solution 1 for Hlawka330.b1r41
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:49:33.288277+00:00
-- url     : https://prove2.me/submissions/70107ce8-7e27-4513-b880-74c3f27450bb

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
private def cap_relativeHlawka330Band1Box0410_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001603/2000000000000:ℚ),(215377/100000000:ℚ),(1109113/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0410_0_valid : cap_relativeHlawka330Band1Box0410_0.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0410_0) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0410_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001603/2000000000000:ℚ),(1109113/100000000:ℚ),(215377/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0410_1_valid : cap_relativeHlawka330Band1Box0410_1.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0410_1) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0410_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1995531316603/2000000000000:ℚ),(40057/2000000:ℚ),(110841/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0410_2_valid : cap_relativeHlawka330Band1Box0410_2.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0410_2) (p:=(539/160:ℚ)) (caps:=![⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0410_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001603/2000000000000:ℚ),(1109113/100000000:ℚ),(1109113/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0410_3_valid : cap_relativeHlawka330Band1Box0410_3.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0410_3) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0410_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995531316603/2000000000000:ℚ),(110841/10000000:ℚ),(40057/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0410_4_valid : cap_relativeHlawka330Band1Box0410_4.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0410_4) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0410_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(215377/100000000:ℚ),(215377/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0410_5_valid : cap_relativeHlawka330Band1Box0410_5.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0410_5) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0410_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977656584969/10000000000000:ℚ),(40057/2000000:ℚ),(215239/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0410_6_valid : cap_relativeHlawka330Band1Box0410_6.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0410_6) (p:=(539/160:ℚ)) (caps:=![⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0410_7 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9986993147469/10000000000000:ℚ),(50237/4000000:ℚ),(215239/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0410_7_valid : cap_relativeHlawka330Band1Box0410_7.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0410_7) (p:=(539/160:ℚ)) (caps:=![⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(17778414997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17778414997/5000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0410_8 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9958983435079/10000000000000:ℚ),(171861/6250000:ℚ),(5371/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0410_8_valid : cap_relativeHlawka330Band1Box0410_8.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0410_8) (p:=(539/160:ℚ)) (caps:=![⟨(17778414997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17778414997/5000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0410_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9955343197469/10000000000000:ℚ),(100079/5000000:ℚ),(100079/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0410_9_valid : cap_relativeHlawka330Band1Box0410_9.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0410_9) (p:=(539/160:ℚ)) (caps:=![⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0410_10 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977656584969/10000000000000:ℚ),(215239/100000000:ℚ),(40057/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0410_10_valid : cap_relativeHlawka330Band1Box0410_10.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0410_10) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0410 : ChartReplay 128 95 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n128 (by decide) (27/19:ℚ) 148565157456357828706947552615683276178955506891898845657592984243708439709883531197271438549865134713683492153003883971329665646972378788678336661311977193246541098448096186133451741501394423675865314940518493437958777933897056544188646283376719173552700217105474150730953242696988425514798442410340674535757558940814793031471270024002685890718174042716949259756942461640126292418187224465678693310646182731590648258538783921805993375356202951964278143480923672683062955982356560968253222435138419681482887654774674378470676738428921485114505755744978207414152850321133359871313477545773190981671323661276390252550893473857423069624982894102899167159783839927429606228825640719236882373148168910741292759711415408645349805795574280502608250528024688964763825329450513599337327752000674510773447482175708372353956154926331745323727243172790792906385221885588189780172907497918116379818701382051845527763574888694530332957290754068590121367869092789909424001327171984080096002038143859889699799609764218552363829812226420846601665921029180982625270670032456349274867962671935689050467527151383489906319227353428783208157966974358070415534348092250265727866707524911611545377531925505332562580250853812636479326339246065316996166709218239285898743972375699678332115049966176191545970224129182903250511032658880700987191752195290241353034418665435373958801973101728880088795601527785588114363608912286981830242584822425661781275228222512646110692598582533259447276933493068593903614435911685233370782722440302207971202859984965629267903873847912287939509210511288210379103155512300950750771646886843668865683968920059605502787191693189333958566772849070114856913132136377856151629876918832866149260629992825209339831479825972033235570561468366492709836915729409457861354462492688531127665135715974878226409759701166389995355683248583562529679220567975109824878385721847397960840505818889297311039119031666875955994622694293411075079008473991742962876329321956153446770207583108929449978701181808058053136850330365837274715833246846942596366734110639336922375324411359402945147425935733188208792776510968050311273821986823771379546553352091369325766724995093564451460335082392259905033698955082078951041982022238309162213217534427925647152153190000312129851855923625728702043463238236057783729934875049121149875349307975633153374316298689923186837033105864003922278772757177288709945732168278644132396980278501201531371256558218035200164744129274594253551732590408 j.val
  caps := ![cap_relativeHlawka330Band1Box0410_0,cap_relativeHlawka330Band1Box0410_1,cap_relativeHlawka330Band1Box0410_2,cap_relativeHlawka330Band1Box0410_3,cap_relativeHlawka330Band1Box0410_4,cap_relativeHlawka330Band1Box0410_5,cap_relativeHlawka330Band1Box0410_6,cap_relativeHlawka330Band1Box0410_7,cap_relativeHlawka330Band1Box0410_8,cap_relativeHlawka330Band1Box0410_9,cap_relativeHlawka330Band1Box0410_10]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0410_0 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3771651977781887863512013830555357953186909747747741007582332530613226475404517519888123460316685496374256045073737143130700314125336600392214666962027944324543727798929914635612600880178730835747135409338737600359279207099867358335405614369886464 (-7843860991354965502710277/1805650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0410_1 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3763551173747743311917789764592662063416147540155630242146734554989014637819586660370371440722488677193329896129015491891638961307447085486194654724259738858411985806417850098633975202227727907368157909813025101502708997820845699513636595105665152 (-15654027684447632788230831/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0410_2 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3769111464282960532769983631579602265132488700074633708603717196103638564793621177291738021921306989843276958352112950145546433853087248671854985701680309441878464576171819414550370608497738693292531784084900513558130602327290101715180477005451523 (-7838577578425405262042777/1805650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0410_3 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3771972823882607562172344552039624859997059036408517579980747663699838603974550818179018882255134289725076947554126842159459044270554845768100622795680920687146386664835934002432363710890937376821497931310267993548202491235247028448810898469441797 (-78445282280924081911113189/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0410_4 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3768550074770961330720869131423864634825023649041103208748695099715313822717319337106422977487067494798884664794533571057004534132582907496758517218781629622431790619307112354904363491870112636571647517567880685953996568996305141392346705473364096 (-78374100242012125241805501/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0410_5 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3771940812203943726743922146135104622445327373159689340686347416659056136022357647609650616463415627070268189009707674091717775177331535633994900947624118027353717674566937319564067283887453569625587122866473941836525842019700542383028861403681029 (-78444616918297482080843001/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0410_6 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3770663288360625659553030946272523111063863779994931074655356046980179850439340301542684447154132383307149912154188225285100938814512688185775265441731256779392139199148625377576684717548072368316373733894697323095789307761235884352979139679506693 (-78418047955802882609270991/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0410_7 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3769405638325948972064730178155549712650327744908056662493920841136586921631009152770361192641192474252315172461074922102251905295391200090357634630047027384307289431362424169180097810769825388004544360272027317199469467224024870121762834770305152 (-78391893884407196926797813/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0410_8 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3771160498233707966405487852355190523361954404496948479168581346852659127501432241132417695638144871510617498066060176644530445516429708111202446173809023783633019859355164937782303229859525440153250672118442095587091625820221267431262850678018305 (-15685677975588717416974023/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0410_9 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3771533802854223762494601568433389443681609163832626054406334892999198576632445678427257331576688636201087531148190409492685725842507381626596462600352168477143832788331455774298330004205706731294650834038428381166244635432742391668824026812797185 (-19609038122097326647340789/4514125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0410_10 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3771836728666155097931483657676052267617076154768929331446312843314307933219829192115958142803750335860047898414062103565976330739050240302893716869661887989851669843240187573247248306728632352752334349175607931186924001351266070044074833885995138 (-15688490435889128139435831/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0410_11 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3770734709046464663284309439584507993972653625764991581586424059835484486467901978792802986239493976260665772377318568443474174616227591311639525984155142565425009642515594816966062929432103892716403748423230661155214000668582397378363676858798336 (-9802441606689748058653207/2257062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0410_12 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3771221369912340166445981030851757478631477740969816566977138263237377832228468436092312162946887456000278730658482362360504280434465362557788678794794563208561416045459624218249480401061486199227321159960391084210547172188754910288895740274561280 (-39214827680717231806588557/9028250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0410_13 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3771757988792597890335940930569939496321555612242058579777506029626940471993497956420387738123257238278843565738389037138539009393864378577330533775165220534589778194084972156466186229259665417854027608489257388672902692139380650805177382490099968 (-15688162813487515911390277/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0410_14 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3771941854081198901616188302400882449914248097570730891932364538994634337540281664044748235273377802646874730834504614207936669552447604478007655877932227533653760585389229691515497175910524874619275066881991657739509623890410671409400621482610816 (-7844463838658388744895277/1805650000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0410 : ChartTree 95 11 :=
  .split 2 false
    (.split 1 true
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0410_0)
        (.leaf leaf_relativeHlawka330Band1Box0410_1))
      (.leaf leaf_relativeHlawka330Band1Box0410_2))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0410_3)
              (.leaf leaf_relativeHlawka330Band1Box0410_4))
            (.split 0 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band1Box0410_5)
                (.leaf leaf_relativeHlawka330Band1Box0410_6))
              (.leaf leaf_relativeHlawka330Band1Box0410_7)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0410_8)
            (.leaf leaf_relativeHlawka330Band1Box0410_9)))
        (.leaf leaf_relativeHlawka330Band1Box0410_10))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0410_11)
            (.leaf leaf_relativeHlawka330Band1Box0410_12))
          (.leaf leaf_relativeHlawka330Band1Box0410_13))
        (.leaf leaf_relativeHlawka330Band1Box0410_14)))

private def supportIndex_relativeHlawka330Band1Box0410 {n : ℕ} (start : ℕ) (h : start+n≤95)
    (j : Fin n) : Fin 95 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0410_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0410.support (supportIndex_relativeHlawka330Band1Box0410 0 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0410_through95 : ∀ j : Fin 31, ((model_relativeHlawka330Band1Box0410.support (supportIndex_relativeHlawka330Band1Box0410 64 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0410 : ∀ j, ((model_relativeHlawka330Band1Box0410.support j).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0410 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0410_through64 a
    rwa [hEq] at hValid
  by_cases ht95 : j.val<95
  · let a : Fin 31 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0410 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0410_through95 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0410_0_valid : leaf_relativeHlawka330Band1Box0410_0.Valid model_relativeHlawka330Band1Box0410 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0410) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0410_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0410_1_valid : leaf_relativeHlawka330Band1Box0410_1.Valid model_relativeHlawka330Band1Box0410 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0410) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0410_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0410_2_valid : leaf_relativeHlawka330Band1Box0410_2.Valid model_relativeHlawka330Band1Box0410 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0410) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0410_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0410_3_valid : leaf_relativeHlawka330Band1Box0410_3.Valid model_relativeHlawka330Band1Box0410 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0410) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0410_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0410_4_valid : leaf_relativeHlawka330Band1Box0410_4.Valid model_relativeHlawka330Band1Box0410 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0410) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0410_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0410_5_valid : leaf_relativeHlawka330Band1Box0410_5.Valid model_relativeHlawka330Band1Box0410 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0410) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0410_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0410_6_valid : leaf_relativeHlawka330Band1Box0410_6.Valid model_relativeHlawka330Band1Box0410 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0410) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0410_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0410_7_valid : leaf_relativeHlawka330Band1Box0410_7.Valid model_relativeHlawka330Band1Box0410 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0410) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0410_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0410_8_valid : leaf_relativeHlawka330Band1Box0410_8.Valid model_relativeHlawka330Band1Box0410 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0410) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0410_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0410_9_valid : leaf_relativeHlawka330Band1Box0410_9.Valid model_relativeHlawka330Band1Box0410 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0410) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0410_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0410_10_valid : leaf_relativeHlawka330Band1Box0410_10.Valid model_relativeHlawka330Band1Box0410 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0410) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0410_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0410_11_valid : leaf_relativeHlawka330Band1Box0410_11.Valid model_relativeHlawka330Band1Box0410 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0410) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0410_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0410_12_valid : leaf_relativeHlawka330Band1Box0410_12.Valid model_relativeHlawka330Band1Box0410 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0410) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0410_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0410_13_valid : leaf_relativeHlawka330Band1Box0410_13.Valid model_relativeHlawka330Band1Box0410 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0410) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0410_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0410_14_valid : leaf_relativeHlawka330Band1Box0410_14.Valid model_relativeHlawka330Band1Box0410 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0410) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0410_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0410 : tree_relativeHlawka330Band1Box0410.Valid model_relativeHlawka330Band1Box0410 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band1Box0410_0_valid,leaf_relativeHlawka330Band1Box0410_1_valid⟩,leaf_relativeHlawka330Band1Box0410_2_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0410_3_valid,leaf_relativeHlawka330Band1Box0410_4_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0410_5_valid,leaf_relativeHlawka330Band1Box0410_6_valid⟩,leaf_relativeHlawka330Band1Box0410_7_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0410_8_valid,leaf_relativeHlawka330Band1Box0410_9_valid⟩⟩,leaf_relativeHlawka330Band1Box0410_10_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0410_11_valid,leaf_relativeHlawka330Band1Box0410_12_valid⟩,leaf_relativeHlawka330Band1Box0410_13_valid⟩,leaf_relativeHlawka330Band1Box0410_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0410 (p : ℝ) (hpa : (539/160 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (276283817/225706250 : ℝ) (9811332849/4514125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0410.orders model_relativeHlawka330Band1Box0410.signs := by
    simpa only [model_relativeHlawka330Band1Box0410,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0410.orders model_relativeHlawka330Band1Box0410.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0410.orders model_relativeHlawka330Band1Box0410.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0410.caps j).Valid (539/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0410_0_valid
    · exact cap_relativeHlawka330Band1Box0410_1_valid
    · exact cap_relativeHlawka330Band1Box0410_2_valid
    · exact cap_relativeHlawka330Band1Box0410_3_valid
    · exact cap_relativeHlawka330Band1Box0410_4_valid
    · exact cap_relativeHlawka330Band1Box0410_5_valid
    · exact cap_relativeHlawka330Band1Box0410_6_valid
    · exact cap_relativeHlawka330Band1Box0410_7_valid
    · exact cap_relativeHlawka330Band1Box0410_8_valid
    · exact cap_relativeHlawka330Band1Box0410_9_valid
    · exact cap_relativeHlawka330Band1Box0410_10_valid
  have hExtra : model_relativeHlawka330Band1Box0410.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0410.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0410,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0410.signs i (model_relativeHlawka330Band1Box0410.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0410 p (539/160 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n128,support_relativeHlawka330Band1Box0410,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0410 valid_relativeHlawka330Band1Box0410
private def model_relativeHlawka330Band1Box0411 : ChartReplay 128 96 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n128 (by decide) (27/19:ℚ) 11700392879889654410865063431306250954429032983703866101919312046613590387970938735108718761382056682022203916131292608967466465426279540155855473651166404362834415489528909962496427838559588813596936095684202597800365218161873613089918784337491697447682274854972683863828260502821098282602308997685037108695496050180395292409148099372632727406541030179777906355764711642639025345971362754111976940728456398497037338909685742925298031316031231599753969516966773665608857098808973490382117664751021039228534512245072489792017785388570781277360017709275853679090917546603269010486955324543265050857828139693010975626281149574327195412658127188002334644689190805428948582079432217934558740583309955568039221056980589689609086584165954531745603722125399305890338206998873823766111946090878938245414611337237627031952929306694812472748065216772620705335374730110768106034216782303991894031455583631673136128358011114591943733093903366753463976975505149415176935954815087810263625601616573309477090239096470656653451054266547143652181271458220639164757118638508967615199321450084266773287169171934455251125864491372326666866732958592037356913174804558617749552040106872980513786296511720886000040406467110551522511530713437842679287331688155906175176211117149818642314837245684485920350540737877288041497020520286879787081495751207134301537582294933135522761938137009470056427197624373447498350189213161460364660596880135281705492695243193722207811744746528148943518085085611465140683385939986811759147203609823927062543823817548202379504512327429705925278253353831078495987380308246441766550443508576491415571867915285757484639508421016493869691672866295146998902270032007156698507846805129383458861735739773406042220037416896779451345491195890405008598330860467459614393214948849379731289168734863566891899217631646287463837094981800704225083007368312543841233842345483555567025236591587933686856057237021403002843740147858976037073935377829624542341790128491483673699014021826457831159403086201509585226230759449054666818341376964047474054270754023510947895595564883122421573275613887350602902018575565862031140624773906086417805708192359925150094012396467076525956803500248969123809075082512469420724512718818736874865818916701716869071239948126720470810949937117272841755043782011540619555084465065396744293601267540071262412963326718196970774889004111970881683947064197247559750809668299555962338367766184852797607385247943353719843698498919179579773132180461002716518827598465512387748 j.val
  caps := ![cap_relativeHlawka330Band1Box0410_0,cap_relativeHlawka330Band1Box0410_5,cap_relativeHlawka330Band1Box0410_6,cap_relativeHlawka330Band1Box0410_1,cap_relativeHlawka330Band1Box0410_9,cap_relativeHlawka330Band1Box0410_4,cap_relativeHlawka330Band1Box0410_2,cap_relativeHlawka330Band1Box0410_3]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0411_0 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3771387809803847673324660140859808875655308897936487870868680226429048989463685883434452780925339904706980263675380725108435341024129528087458361762899873074360755067297108386638526868428131806625219671929453724241642863307249100415041956795822209 (-78433115616135542817240303/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0411_1 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3771438965977075369544234035167729217974121676874414854173255311645263310786241986628288409683641045326232359076392749765981729546856953032559708678686802698145495060565491310730938785369639268391979253121687669028870949768883452653212329251745921 (-2451068100936361421629167/564265625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0411_2 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3771730899983964337954030888206193129599413410605975217151773698476209741838196344015778728816813468467225329179562909229100462566289821628525731388629746712446988959364717326914661952894014448893939977162243842921010180920546417157947363093614721 (-9805031462308679099694711/2257062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0411_3 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3771576962619518353909287524123537218182262864303512942024995623410944908917910547752039937743859078290597039634527349993848770198215795948355721003150976193146118019391409665996751572608746621255429026013638753945369461708583954631760037470929025 (-9804631317915412281490707/2257062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0411_4 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3771356371157673994526555308374989661457316028949115492267611526227721398202426142492833389801123668330260828223044482393133822527244646333730301766719800318319787669248616470940198896933291245635970839175993133318933246070224589403284438768078979 (-15686492450417205836726523/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0411_5 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3771475145164759787120262346137776597724156450826678494786977369547182774082829876982180943257531240784646571289672140167667352490780257130049522268504664320559347833434334844123851195819797288899468685077736745492732516690836470591302151294673027 (-9804366641694509463246957/2257062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0411_6 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3771906560489180641040512194979875183139535943998359336893591279184891342084643101146448888037024888309083568865335799338138592492426187149961472951869733255020240188057527158474145082881000088100143528559547065017353149703385956389509413391061252 (-612843003607171670258073/141066406250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0411_7 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3770227601339458032831853439908820971830920124882989868642202342847896719317945329627412763727708715072776407754640466103335919166296227967653184958638508323957784119318379265659193470777315301201802775092629060362627343427288033957790748978467076 (-78408988122453004163993001/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0411_8 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3770451292386136121731560196013414239000450525725579091707047163668075088478552788108086492403402958988154796148500276360149134927180104888061201254011637292666819857702002985791594832515748800111634408624575782189554482982631044668992315139313924 (-78413641869681453051335313/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0411_9 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3771086472854731184685870924007312794554737905575446310632198768530147763347600793958461458793890765646797488669940838315721405891634344683227361082620925146079782781974432358299466794122276420403442614856919953225727408766830087670334021345898625 (-7842684942303976704185277/1805650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0411_10 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3771773278341317035820485542178168891093865488563966877787498694103611380115480930075190216931913296981311598387682436772027829653665302654991360930719808284598091979389659998934090713168070044761838519268631024679360398114419081868893801272594694 (-15688226602463887355945277/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0411_11 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3768480399229524227236827475234153887235466125988010399011993052993403292715790112243689944815496636744264648809007234602969011488863586372910558122741169628602672470674646715945921548590850774103975322704589021454359096639388973785934985249181959 (-15674530087887276727890831/3611300000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0411 : ChartTree 96 8 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0411_0)
            (.leaf leaf_relativeHlawka330Band1Box0411_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0411_2)
            (.leaf leaf_relativeHlawka330Band1Box0411_3)))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0411_4)
            (.leaf leaf_relativeHlawka330Band1Box0411_5))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0411_6)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0411_7)
              (.leaf leaf_relativeHlawka330Band1Box0411_8)))))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0411_9)
        (.leaf leaf_relativeHlawka330Band1Box0411_10)))
    (.leaf leaf_relativeHlawka330Band1Box0411_11)

private def supportIndex_relativeHlawka330Band1Box0411 {n : ℕ} (start : ℕ) (h : start+n≤96)
    (j : Fin n) : Fin 96 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0411_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0411.support (supportIndex_relativeHlawka330Band1Box0411 0 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0411_through96 : ∀ j : Fin 32, ((model_relativeHlawka330Band1Box0411.support (supportIndex_relativeHlawka330Band1Box0411 64 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0411 : ∀ j, ((model_relativeHlawka330Band1Box0411.support j).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0411 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0411_through64 a
    rwa [hEq] at hValid
  by_cases ht96 : j.val<96
  · let a : Fin 32 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0411 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0411_through96 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0411_0_valid : leaf_relativeHlawka330Band1Box0411_0.Valid model_relativeHlawka330Band1Box0411 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0411) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0411_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0411_1_valid : leaf_relativeHlawka330Band1Box0411_1.Valid model_relativeHlawka330Band1Box0411 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0411) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0411_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0411_2_valid : leaf_relativeHlawka330Band1Box0411_2.Valid model_relativeHlawka330Band1Box0411 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0411) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0411_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0411_3_valid : leaf_relativeHlawka330Band1Box0411_3.Valid model_relativeHlawka330Band1Box0411 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0411) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0411_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0411_4_valid : leaf_relativeHlawka330Band1Box0411_4.Valid model_relativeHlawka330Band1Box0411 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0411) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0411_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0411_5_valid : leaf_relativeHlawka330Band1Box0411_5.Valid model_relativeHlawka330Band1Box0411 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0411) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0411_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0411_6_valid : leaf_relativeHlawka330Band1Box0411_6.Valid model_relativeHlawka330Band1Box0411 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0411) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0411_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0411_7_valid : leaf_relativeHlawka330Band1Box0411_7.Valid model_relativeHlawka330Band1Box0411 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0411) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0411_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0411_8_valid : leaf_relativeHlawka330Band1Box0411_8.Valid model_relativeHlawka330Band1Box0411 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0411) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0411_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0411_9_valid : leaf_relativeHlawka330Band1Box0411_9.Valid model_relativeHlawka330Band1Box0411 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0411) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0411_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0411_10_valid : leaf_relativeHlawka330Band1Box0411_10.Valid model_relativeHlawka330Band1Box0411 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0411) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0411_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0411_11_valid : leaf_relativeHlawka330Band1Box0411_11.Valid model_relativeHlawka330Band1Box0411 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0411) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band1Box0411_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0411 : tree_relativeHlawka330Band1Box0411.Valid model_relativeHlawka330Band1Box0411 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0411_0_valid,leaf_relativeHlawka330Band1Box0411_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0411_2_valid,leaf_relativeHlawka330Band1Box0411_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0411_4_valid,leaf_relativeHlawka330Band1Box0411_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0411_6_valid,⟨leaf_relativeHlawka330Band1Box0411_7_valid,leaf_relativeHlawka330Band1Box0411_8_valid⟩⟩⟩⟩,⟨leaf_relativeHlawka330Band1Box0411_9_valid,leaf_relativeHlawka330Band1Box0411_10_valid⟩⟩,leaf_relativeHlawka330Band1Box0411_11_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0411 (p : ℝ) (hpa : (539/160 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (276283817/225706250 : ℝ) (9811332849/4514125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0411.orders model_relativeHlawka330Band1Box0411.signs := by
    simpa only [model_relativeHlawka330Band1Box0411,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0411.orders model_relativeHlawka330Band1Box0411.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0411.orders model_relativeHlawka330Band1Box0411.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0411.caps j).Valid (539/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0410_0_valid
    · exact cap_relativeHlawka330Band1Box0410_5_valid
    · exact cap_relativeHlawka330Band1Box0410_6_valid
    · exact cap_relativeHlawka330Band1Box0410_1_valid
    · exact cap_relativeHlawka330Band1Box0410_9_valid
    · exact cap_relativeHlawka330Band1Box0410_4_valid
    · exact cap_relativeHlawka330Band1Box0410_2_valid
    · exact cap_relativeHlawka330Band1Box0410_3_valid
  have hExtra : model_relativeHlawka330Band1Box0411.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0411.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0411,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0411.signs i (model_relativeHlawka330Band1Box0411.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0411 p (539/160 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n128,support_relativeHlawka330Band1Box0411,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0411 valid_relativeHlawka330Band1Box0411
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (539/160 : ℝ)≤p) (hb : p≤(27/8 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (276283817/225706250 : ℝ) (9811332849/4514125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0410 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0411 p ha hb X h he ht

#print axioms solution
