-- Prove2me | solution 1 for Hlawka320.b0r56p90
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:36:33.931156+00:00
-- url     : https://prove2.me/submissions/8c22cbea-2fc9-4ce9-9ab3-23a8a4ac64e7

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

def gridExponentsRelative1033d320n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113386266012, 10113386266015), (10227167707764, 10227167707767), (10341342646805, 10341342646808),
  (10455909424594, 10455909424597), (10570866402114, 10570866402117), (10686211959498, 10686211959501), (10801944495662, 10801944495665),
  (10918062427950, 10918062427953), (11034564191787, 11034564191790), (11151448240345, 11151448240348), (11268713044210, 11268713044213),
  (11386357091064, 11386357091067), (11504378885373, 11504378885376), (11622776948083, 11622776948086), (11741549816323, 11741549816326),
  (11860696043114, 11860696043117), (11980214197092, 11980214197095), (12100102862227, 12100102862230), (12220360637558, 12220360637561),
  (12340986136931, 12340986136934), (12461977988743, 12461977988746), (12583334835691, 12583334835694), (12705055334529, 12705055334532),
  (12827138155834, 12827138155837), (12949581983768, 12949581983771), (13072385515852, 13072385515855), (13195547462749, 13195547462752),
  (13319066548044, 13319066548047), (13442941508030, 13442941508033), (13567171091506, 13567171091509), (13691754059572, 13691754059575),
  (13816689185432, 13816689185435), (13941975254202, 13941975254205), (14067611062716, 14067611062719), (14193595419349, 14193595419352),
  (14319927143830, 14319927143833), (14446605067067, 14446605067070), (14573628030974, 14573628030977), (14700994888302, 14700994888305),
  (14828704502473, 14828704502476), (14956755747417, 14956755747420), (15085147507415, 15085147507418), (15213878676940, 15213878676943),
  (15342948160509, 15342948160512), (15472354872531, 15472354872534), (15602097737162, 15602097737165), (15732175688160, 15732175688163),
  (15862587668748, 15862587668751), (15993332631475, 15993332631478), (16124409538082, 16124409538085), (16255817359367, 16255817359370),
  (16387555075062, 16387555075065), (16519621673698, 16519621673701), (16652016152490, 16652016152493), (16784737517208, 16784737517211),
  (16917784782059, 16917784782062), (17051156969573, 17051156969576), (17184853110485, 17184853110488), (17318872243624, 17318872243627),
  (17453213415801, 17453213415804), (17587875681701, 17587875681704), (17722858103779, 17722858103782), (17858159752150, 17858159752153),
  (17993779704492, 17993779704495), (18129717045945, 18129717045948), (18265970869007, 18265970869010), (18402540273443, 18402540273446),
  (18539424366188, 18539424366191), (18676622261252, 18676622261255), (18814133079630, 18814133079633), (18951955949210, 18951955949213),
  (19090090004687, 19090090004690), (19228534387475, 19228534387478), (19367288245622, 19367288245625), (19506350733724, 19506350733727),
  (19645721012845, 19645721012848), (19785398250436, 19785398250439), (19925381620254, 19925381620257), (20065670302285, 20065670302288),
  (20206263482665, 20206263482668), (20347160353609, 20347160353612), (20488360113332, 20488360113335), (20629861965977, 20629861965980),
  (20771665121547, 20771665121550), (20913768795829, 20913768795832), (21056172210328, 21056172210331), (21198874592199, 21198874592202),
  (21341875174177, 21341875174180), (21485173194514, 21485173194517), (21628767896913, 21628767896916), (21772658530463, 21772658530466),
  (21916844349579, 21916844349582), (22061324613938, 22061324613941), (22206098588416, 22206098588419), (22351165543035, 22351165543038),
  (22496524752898, 22496524752901), (22642175498131, 22642175498134), (22788117063832, 22788117063835), (22934348740006, 22934348740009),
  (23080869821520, 23080869821523), (23227679608039, 23227679608042), (23374777403977, 23374777403980), (23522162518447, 23522162518450),
  (23669834265202, 23669834265205), (23817791962589, 23817791962592), (23966034933500, 23966034933503), (24114562505317, 24114562505320),
  (24263374009868, 24263374009871), (24412468783374, 24412468783377), (24561846166409, 24561846166412), (24711505503846, 24711505503849),
  (24861446144814, 24861446144817), (25011667442655, 25011667442658), (25162168754875, 25162168754878), (25312949443103, 25312949443106),
  (25464008873046, 25464008873049), (25615346414449, 25615346414452), (25766961441049, 25766961441052), (25918853330537, 25918853330540),
  (26071021464516, 26071021464519), (26223465228459, 26223465228462), (26376184011672, 26376184011675), (26529177207253, 26529177207256),
  (26682444212055, 26682444212058), (26835984426645, 26835984426648), (26989797255272, 26989797255275), (27143882105823, 27143882105826),
  (27298238389792, 27298238389795)
]

def supportGridRelative1033d320n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative1033d320n128[i.val]!⟩

theorem supportGridValidRelative1033d320n128 : supportGridRelative1033d320n128.Valid (1033/713:ℚ) (1033/713:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (413/128 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2396452826317/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (331981821963/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12396452826317/10000000000000 : ℝ) ^ (413/128 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12396452826317/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(413/128:ℚ)) ⟨12396452826317, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3514090484033/2500000000000 : ℝ) ^ (413/128 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3514090484033/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(413/128:ℚ)) ⟨3514090484033, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (413/128 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(24207613/20650000:ℚ),(59077707/25812500:ℚ),(709413/1000000:ℚ),(2396452826317/10000000000000:ℚ),(331981821963/2000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560900_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32297/50000000:ℚ),(151099/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560900_0_valid : cap_relativeHlawka320Band0BoxCap560900_0.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560900_0) (p:=(413/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(651330811/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(651330811/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560900_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(151099/50000000:ℚ),(151099/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560900_1_valid : cap_relativeHlawka320Band0BoxCap560900_1.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560900_1) (p:=(413/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560900_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999702996159/1000000000000:ℚ),(539801/100000000:ℚ),(30217/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560900_2_valid : cap_relativeHlawka320Band0BoxCap560900_2.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560900_2) (p:=(413/128:ℚ)) (caps:=![⟨(651330811/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(651330811/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560900_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9997029957331/10000000000000:ℚ),(539801/100000000:ℚ),(16147/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560900_3_valid : cap_relativeHlawka320Band0BoxCap560900_3.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560900_3) (p:=(413/128:ℚ)) (caps:=![⟨(651330811/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(651330811/5000000000000:ℚ),(651330811/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(651330811/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560900_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9994060475883/10000000000000:ℚ),(539753/100000000:ℚ),(539753/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560900_4_valid : cap_relativeHlawka320Band0BoxCap560900_4.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560900_4) (p:=(413/128:ℚ)) (caps:=![⟨(651330811/5000000000000:ℚ),(651330811/5000000000000:ℚ)⟩,⟨(651330811/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(651330811/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560900_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(49861600247/50000000000:ℚ),(37743/12500000:ℚ),(1258297/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560900_5_valid : cap_relativeHlawka320Band0BoxCap560900_5.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560900_5) (p:=(413/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(114134202671/10000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(114134202671/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560900_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(151099/50000000:ℚ),(352349/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560900_6_valid : cap_relativeHlawka320Band0BoxCap560900_6.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560900_6) (p:=(413/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(114134202671/10000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(114134202671/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560900_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(49861600247/50000000000:ℚ),(1258297/50000000:ℚ),(704109/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560900_7_valid : cap_relativeHlawka320Band0BoxCap560900_7.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560900_7) (p:=(413/128:ℚ)) (caps:=![⟨(6096684459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(114134202671/10000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(114134202671/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560900_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(352349/25000000:ℚ),(352349/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560900_8_valid : cap_relativeHlawka320Band0BoxCap560900_8.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560900_8) (p:=(413/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(114134202671/10000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(114134202671/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560900 : ChartReplay 128 104 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1033d320n128 (by decide) (1033/713:ℚ) 14649178445773546425208655810663027166456448814787636532587845977898582733947245514698348460617201522929545158956255205349107204149645310986981962158167678279969489015983447163663726575896138528738338938400666685619481316431524627550200494009129577297638931210136702256395466978150346175862883217991471091748646745519074590818129210350747794408640020952498397347205325473110931058704300560363768092353447507240217520661401936156765867597403010785220012764729473848416614506137171692486525415488932319686841656507991283947881569284298088113706693907276183787245519259480265383774880784846130043100687350471075933772499495281668094115088426466894514958754519465950725912152104763812849324858120743465350778166515718348012876077949826948873092959565168437276436674086107333366161891072776974137341084154302435107350541196579219841160170553343549551453011727092543553104509679835307260834503074369663856296298828807995977040108059375839852816159567873639599394388231895320324243905796911044886197645129424297464098235470748961877515206377689305844019750728515980858188231521417391513703579074707190247165550300302417859454191561702080961653449584470739601719132236655701913247482787910822979890769452111414859819147183777582985801573201886814530318653920749410191176796074229050038053998393383329955014448599450005932418372623373024912014623722409530301300516953317167011473046435697954561770164400677024649916651230351274695382912240660603851872450780043375792361528636362744536766703628374756231424796407184619763083701978658105478412328999438471462712091095001635981960525589572398817369499346584408409162540961477045112972884581731997199090383304729395413308410086829352528358423180491357393135036170556552870076191940302499641655398584505937453455018109849281654449543058242205188234533389280504962371712895593677436724456883892119090213570756455971774690470459772716847541733229238536372187954050420946874814239118890743776038749914971566031411162629540100755514067250850388575462751792730040857147815378078088266026984505651210858044219233450529088079623265621991809528763702705176375144997941326559909533685510828986231235734336199739696122463461288575118839289413032622644751611397255245171122139994807021260814022934756367406449665224823175512323735637029828619534583581815850396702623921573800535179594386280268976879511703259722268737438427765170691579380677910056096890848381359860143333086580730149445997075730138793960704746544956166910490963071687677893071596124747563454468849338939379445666832797456079187275520078670308131964164774685667898720200345261696392942497326378935497311298362624888507940081453416225195744568816772393485652733021032151333228477032224057314734325094757 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560900_0,cap_relativeHlawka320Band0BoxCap560900_1,cap_relativeHlawka320Band0BoxCap560900_2,cap_relativeHlawka320Band0BoxCap560900_3,cap_relativeHlawka320Band0BoxCap560900_4,cap_relativeHlawka320Band0BoxCap560900_5,cap_relativeHlawka320Band0BoxCap560900_6,cap_relativeHlawka320Band0BoxCap560900_7,cap_relativeHlawka320Band0BoxCap560900_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560900_0 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3501981168737183740846659157271374235558430520311768801165875326373963651474707186562127869774679357107545311562169614111164304654210202019655563765564707879696023165097018599546739426722113115415399418795392582260843717770256559489893584434630785 (-16658218667290309071/4130000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_1 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3502006356119827166157132170209498003716009891199446097813704586459720313315360878282119779350890182104030600237762224412518928051619371161343952802309452798921018995345484349782141465924808547264414112261246403838832560338044612518776318387081345 (-16658338458687633323073/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_2 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3502080537780392755292372430457137036919431740321584100866644242771998019629429157286624643242294456778934096068958960244446084055729400236084380102642996330095532890219192406072122849933312552311982325948950910362158679690618466037725476065599746 (-1665869126719874602737/413000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_3 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3501875392148855864279511731680743163613251363047172541853031051160157196244727627811228151943709167251899117180586979137381128871530319935251201144076461976011972905508965975095416560288234326624685363403509125962070709002470612694347928377380995 (-16657715425989046920633/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_4 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3502092727744277970870528987153606632424498493040537039976321283080957459557782022059369628838697703001230298450406558627278035711148610366506766075542686099937290360401668117103915360792134900739443945504508616018830310375600055806519875704676612 (-16658749385125644208443/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_5 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3501954027834687331134066171266489684817600714618329540964169449270805081854223725473206274707480143445253218072673025282059865331694000505576923542953143828112004265868969080728633641929568229819439080005935239859073917871092419906554372152946819 (-16658089781619810482367/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_6 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3502099421805642127322225964994977083794238284932436144057500154704406822215430927805324165414897326876365690413109670549050361143633824973193703057667688408316949900095344790807340837925314407725116060888690265015346641553508933880023228724240644 (-16658781401436459861831/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_7 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3501956137636128857885025002404102911419159246425111966825544686948439604642898048459967689431664057784243403028411664344018192304672127990762369468984995117728705081751581403060976183911562855096138792469684515362384419474403904376482388561727619 (-16658099468292144639003/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_8 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3501877580091091493253207434083955801577183162907380653085233860781423347238473266300454480450697018912087927392867132588423005817319358205685920264810403052027889985711269166710868768615370450390725633390324167552560973996227408543831887649923332 (-520553940950104746327/129062500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_9 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3501993072184823616148955992016187302453225904636179169324460192273224750496122838299009774418967932150020651334988459207205152073014793304855024711065943844737201800374462861179020666426432227509270087529298040055616578669485195758417724578423044 (-4164568890177746460927/1032500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_10 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3494486476796215164768457062266253662398399977317280595880380284486905443338321706660765616892255226965167122062936758721594808237521123644923616980019706325204812738932109177612468156762894840034987718767719337854962960795083504882070067601694977 (-16622567981175350477643/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_11 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3496931398056983244513658031418448367693118065484624101285342288878761420898238059173096348012166167085136786032979851756182570141180091898907445274012617649341161943647380686173368793428068300859765826066108124301484348270314501957979570323284225 (-16634198071480003867443/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_12 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3501026522655232947399396313368189445931257764071432154430647628172630594887383139329883152417486306981692874572106468545011343760755419357431635900326734634851775576986864210946703161887214612034861578546982903766867452694675441672034029266014338 (-1665367785226136697/413000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_13 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3501561161968706356663927863392966754035762327754263977382324580682573733196196766078391253898014248458731810497037462811177864095291572893020992097851388978193649209107226871990168923419419998045547065670778793192885800447867868501233313054679302 (-16656220678101492307557/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_14 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3501433323629501020388557875963865135384646905148088973002201531256151039094705486982498440207034787746249332928894407077482922519168772019312073799625343815655250673442458834315589464390051673430918650796780097655481528587609519047249561932751110 (-8327806281667332888657/2065000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_15 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3501850751751771713290518809822520611759356538615327957373489094423142310585352402385609312789840761545519506569068491362737983061884597482409731209216820253363197862793489342267891660789536863395801632465035014220890358506007871073245230727446656 (-8328799053800989892343/2065000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_16 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3494630828889914591886295031173879794432213476963728259723867285290875154669150696872381854887369413861691523112213676011586470360126004024908466512154941694106575458205764138019101807911405658327012085336170021996318488384048205045505832605560960 (-16623254876650818309/4130000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_17 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3497750756377354724582580071743840858806382105969878221955661317344615615821820835537663435023233876099374193893999390274953288289363236075176345894895558163816028263359792685806177299669310969969470904478033102177686907156491436223940198418100352 (-5199404862637652901/1290625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_18 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3498440765636500882534520561348975324384694312371794207563892952208526005502486462025673886962513247778247936402045756791531366831950258081047407815105478114819919457991381380025264087459317607986078677477867718411946862489369984678822230557900928 (-83206887727727734431/20650000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560900_19 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3500815490417204445437508748326809873070413518241021278718033950437856686951761342871463653776292086703881971871565828592450444275958608845811213413019852771458812545460998442369640041005687129433571429472520007056173371628080774498070930185580672 (-83263369129708343211/20650000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560900 : ChartTree 104 9 :=
  .split 0 false
    (.split 2 false
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.split 2 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560900_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560900_1))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560900_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560900_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560900_4)))
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560900_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560900_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560900_7)
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560900_8)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560900_9))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560900_10))
            (.leaf leaf_relativeHlawka320Band0BoxCap560900_11))
          (.leaf leaf_relativeHlawka320Band0BoxCap560900_12))
        (.leaf leaf_relativeHlawka320Band0BoxCap560900_13))
      (.leaf leaf_relativeHlawka320Band0BoxCap560900_14))
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560900_15)
            (.leaf leaf_relativeHlawka320Band0BoxCap560900_16))
          (.leaf leaf_relativeHlawka320Band0BoxCap560900_17))
        (.leaf leaf_relativeHlawka320Band0BoxCap560900_18))
      (.leaf leaf_relativeHlawka320Band0BoxCap560900_19))

private def supportIndex_relativeHlawka320Band0BoxCap560900 {n : ℕ} (start : ℕ) (h : start+n≤104)
    (j : Fin n) : Fin 104 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560900_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560900.support (supportIndex_relativeHlawka320Band0BoxCap560900 0 (by decide) j)).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560900_through104 : ∀ j : Fin 40, ((model_relativeHlawka320Band0BoxCap560900.support (supportIndex_relativeHlawka320Band0BoxCap560900 64 (by decide) j)).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560900 : ∀ j, ((model_relativeHlawka320Band0BoxCap560900.support j).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560900 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560900_through64 a
    rwa [hEq] at hValid
  by_cases ht104 : j.val<104
  · let a : Fin 40 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560900 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560900_through104 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560900_0_valid : leaf_relativeHlawka320Band0BoxCap560900_0.Valid model_relativeHlawka320Band0BoxCap560900 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560900_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_1_valid : leaf_relativeHlawka320Band0BoxCap560900_1.Valid model_relativeHlawka320Band0BoxCap560900 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560900_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_2_valid : leaf_relativeHlawka320Band0BoxCap560900_2.Valid model_relativeHlawka320Band0BoxCap560900 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560900_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_3_valid : leaf_relativeHlawka320Band0BoxCap560900_3.Valid model_relativeHlawka320Band0BoxCap560900 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560900_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_4_valid : leaf_relativeHlawka320Band0BoxCap560900_4.Valid model_relativeHlawka320Band0BoxCap560900 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560900_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_5_valid : leaf_relativeHlawka320Band0BoxCap560900_5.Valid model_relativeHlawka320Band0BoxCap560900 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560900_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_6_valid : leaf_relativeHlawka320Band0BoxCap560900_6.Valid model_relativeHlawka320Band0BoxCap560900 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560900_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_7_valid : leaf_relativeHlawka320Band0BoxCap560900_7.Valid model_relativeHlawka320Band0BoxCap560900 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560900_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_8_valid : leaf_relativeHlawka320Band0BoxCap560900_8.Valid model_relativeHlawka320Band0BoxCap560900 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560900_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_9_valid : leaf_relativeHlawka320Band0BoxCap560900_9.Valid model_relativeHlawka320Band0BoxCap560900 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560900_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_10_valid : leaf_relativeHlawka320Band0BoxCap560900_10.Valid model_relativeHlawka320Band0BoxCap560900 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560900_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_11_valid : leaf_relativeHlawka320Band0BoxCap560900_11.Valid model_relativeHlawka320Band0BoxCap560900 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560900_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_12_valid : leaf_relativeHlawka320Band0BoxCap560900_12.Valid model_relativeHlawka320Band0BoxCap560900 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560900_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_13_valid : leaf_relativeHlawka320Band0BoxCap560900_13.Valid model_relativeHlawka320Band0BoxCap560900 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560900_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_14_valid : leaf_relativeHlawka320Band0BoxCap560900_14.Valid model_relativeHlawka320Band0BoxCap560900 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560900_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_15_valid : leaf_relativeHlawka320Band0BoxCap560900_15.Valid model_relativeHlawka320Band0BoxCap560900 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560900_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_16_valid : leaf_relativeHlawka320Band0BoxCap560900_16.Valid model_relativeHlawka320Band0BoxCap560900 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560900_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_17_valid : leaf_relativeHlawka320Band0BoxCap560900_17.Valid model_relativeHlawka320Band0BoxCap560900 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560900_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_18_valid : leaf_relativeHlawka320Band0BoxCap560900_18.Valid model_relativeHlawka320Band0BoxCap560900 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560900_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560900_19_valid : leaf_relativeHlawka320Band0BoxCap560900_19.Valid model_relativeHlawka320Band0BoxCap560900 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560900) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560900_19 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560900 : tree_relativeHlawka320Band0BoxCap560900.Valid model_relativeHlawka320Band0BoxCap560900 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560900_0_valid,leaf_relativeHlawka320Band0BoxCap560900_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560900_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560900_3_valid,leaf_relativeHlawka320Band0BoxCap560900_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560900_5_valid,leaf_relativeHlawka320Band0BoxCap560900_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560900_7_valid,⟨leaf_relativeHlawka320Band0BoxCap560900_8_valid,leaf_relativeHlawka320Band0BoxCap560900_9_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560900_10_valid⟩,leaf_relativeHlawka320Band0BoxCap560900_11_valid⟩,leaf_relativeHlawka320Band0BoxCap560900_12_valid⟩,leaf_relativeHlawka320Band0BoxCap560900_13_valid⟩,leaf_relativeHlawka320Band0BoxCap560900_14_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560900_15_valid,leaf_relativeHlawka320Band0BoxCap560900_16_valid⟩,leaf_relativeHlawka320Band0BoxCap560900_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560900_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560900_19_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560900 (p : ℝ) (hpa : (413/128 : ℝ)≤p) (hpb : p≤(1033/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (24207613/20650000 : ℝ) (59077707/25812500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560900.orders model_relativeHlawka320Band0BoxCap560900.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560900,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560900.orders model_relativeHlawka320Band0BoxCap560900.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560900.orders model_relativeHlawka320Band0BoxCap560900.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560900.caps j).Valid (413/128 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560900_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560900_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560900_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560900_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560900_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560900_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560900_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560900_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560900_8_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560900.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560900.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560900,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560900.signs i (model_relativeHlawka320Band0BoxCap560900.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560900 p (413/128 : ℝ) (1033/320:ℚ) (1033/713:ℚ) supportGridRelative1033d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1033d320n128,support_relativeHlawka320Band0BoxCap560900,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560900 valid_relativeHlawka320Band0BoxCap560900
private def cap_relativeHlawka320Band0BoxCap560901_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(49861600247/50000000000:ℚ),(1258297/50000000:ℚ),(37743/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560901_6_valid : cap_relativeHlawka320Band0BoxCap560901_6.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560901_6) (p:=(413/128:ℚ)) (caps:=![⟨(6096684459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560901_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(352349/25000000:ℚ),(151099/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560901_7_valid : cap_relativeHlawka320Band0BoxCap560901_7.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560901_7) (p:=(413/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560901_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(49861600247/50000000000:ℚ),(704109/50000000:ℚ),(1258297/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560901_10_valid : cap_relativeHlawka320Band0BoxCap560901_10.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560901_10) (p:=(413/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(114134202671/10000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(114134202671/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560901 : ChartReplay 128 183 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1033d320n128 (by decide) (1033/713:ℚ) 1053262648511725538596228037629672353859399024363558630977717665501010301980709085004886257813540025510596983345952869544454057723700454829010231880057654667687348246407920189995607190813914611090346599425900160333815629826586214786588483837588617188902785901238374516108376678407586522392392749006522764243909279160158165944608347408808461213864171080849223231970732617757454781358983226657894072729576543942327160099125971450375951016136999222349156968925965337652238872574339449451752093425454616140628628551827784807640631427978162950396134748039804526833491520296805437538721977338275912256076959743406051234689207050000777437380766710463147866546707469324507820597508695119789386158578290616866030623445712319605934084741622252320867815273805853019668098464823586483483780880752666914085226718844220371707094648783445611820451313294650587137408024889038001383018796508337680833258031072496185232396048554612047163102546451171401053275668654040728763398934372301903552645312628737205492670632715327800512621806494751645372408677558281038956776371685928204861849426218312002383870203047044955119367774906845374277626619202917714520126599571764519998120247035704021088802871629725986350895918342432561492512575792004562351825272185219758462645405984592506364339986233632865382331571623044722012789785798013571036548867854694574232928681552850801969532337943331762394211229739898833644758621728284264178907923921685918298515707123878732788830655385845703542978157531137294312455350221951996052460514253322830399103935282149089752543802985732928688221442429746590260710524567118221357040381161944475343041066429372878713881607504846357072142521723081102968045188267115025918482883582444879794437519045895224071092893403989375782516308329636809879488781320856561316066042313034148065585905694102494848717466959784984921688142750680789702107414337578780009120887952568414332479688569222108984201787475786076054589685452402199246206557275793834832301007899987655847522922439874717027449023690455593870394497989578086772108008648871360988952153244089297735095237202367401529005944801511717802848488820616855953546772285138445848166361885887194071995006954294630492842167328249545295389300476985565441695807426872756903107442184494920964226455381659270157634861874980627520372194218494486145482845583880665911401801230414155851840138324870851300601291994924344156648749227360769532925286550621808886005483631353537502477455258213860599559284671512624747631717077929814811910720786394570005185038212342302842052525671324713964823314816370442739970717391311475309327324171080635962963010784813463197717340334717317145379319882049678012197155405869043032376986160756304548375316089614186838566751637115769323393827480234110524829886059984765246081033596421813380490735385055959049672296224260891705789527469464017941100743837598924659701440518762218898424924002246978466447739670359301011372079086907938979681868279541617597248912048986087399545868584115274061755363340789748819792563162316414951049112196624268033228644561896978917518416117102836793534609563910678792610759737968816312212972268506875772653584504447142361343467773984854937764911886539069810057293049166831699553521172068163522886230389701731006399508758875210564474527670327232587733779763440665546532421442265852880770421794436364193155170825872347545104195007554307620605765467673445472735078095614337127997128143967162627469553396297078313761466526287761569041402235167240485773602062902970575123919967464430845108316902858141825538527817778501824236214234895310988894090667234989945859960848746323789153820073108476295231758931837275136428024181963242705866253530568955426852939882417110021564543510198939907908440872129383863943968764613510239316308643529920747101352206294518363833264356560149414287481006852062839878836708595575458024869885102234496883959726961671826842502636863563620771987205590198184747428273924823519942122592182036767917617979128059633909739157120146468211457467065284092112468096866479123586375491075600291663777071203279321941002837294205674608480407779415068420715882493021825390817757604639346649129883910411144114927545656817757753383791552557872459498361104954336877452710653161817583446156141801846744230234119897787252199121208946338356982762552347298740230728455141783980511868500661098407515804288999515604229630016137789925499625820776416813428811652452089546041599965482912104595624540293937672838337585644386178006995871767052992605874019205975112520350259056606280397963831621865845849250540641833157432575369107086862231361862338626009569519733192321726486759206827160772576749647363864352309046757419541860469892850423563986204340954378530594094484395200756340646939360809484592277096719769689496391241574168943411880449019853122957 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560900_0,cap_relativeHlawka320Band0BoxCap560900_1,cap_relativeHlawka320Band0BoxCap560900_2,cap_relativeHlawka320Band0BoxCap560900_3,cap_relativeHlawka320Band0BoxCap560900_4,cap_relativeHlawka320Band0BoxCap560900_5,cap_relativeHlawka320Band0BoxCap560901_6,cap_relativeHlawka320Band0BoxCap560901_7,cap_relativeHlawka320Band0BoxCap560900_7,cap_relativeHlawka320Band0BoxCap560900_8,cap_relativeHlawka320Band0BoxCap560901_10,cap_relativeHlawka320Band0BoxCap560900_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560901_0 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3502050766137827159047069352795145759324793562583437900093093653842611182682312345126247926446680276591090039605681104709065528596846820793765435587984024857737240330680846746722983425437697188382287262122970882607106907681098494764171399441301633 (-16658550042418986489/4130000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_1 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3501905919152431913329827357108828589049283834494942226841687666263868126525936143613452793312567555769939934647106476907589298995983619641518191002828742878205066389639169231785722015871625917656299925290312458156895085128724884504955477683396737 (-16657860722877673510557/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_2 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3502081501516853215306550360832753655292914610884619018551255990075541421877002386307132072825487165810799955324357865153567777103133481299302028241211480935144193074514915613237622809817639820879456714258930934578673088936393239884593379221938305 (-1665869582446021051863/413000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_3 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3502124713376010502464432432775221833367260606236545461121910673962212736929725258828973719045185081097064181984329890687518676220103294267612913219610137842493102210502722658479973650994123811226034043093322157375954138130310117143513546434765058 (-16658901380419626249813/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_4 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3501919177040502866604466150531082033680673365896350529094693948746314895841341636643867531370724343685479660324510156457269018363588632597100991649057127760512228423596758699700774415850947280539999300983673312169530124919385664936496194895691907 (-16657923637635589652997/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_5 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3502101792076397445416310698438888425821458407376972477081595219239667356212796772930131611260101390019513273423543079868397936428878150226043322850325763331470800509155948304007465461798301282763857695937427700672583865614026635000691606451347716 (-16658792384309447383539/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_6 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3502002110470011922324041345196422335839658282092543844465270816442056261285145596910742425014344182286446399173352017952893698079212326606429973295109161384046505005073168896032319553567778753058020108870187043970622159754154074855168357845061763 (-8329159103349216329223/2065000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_7 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3501930090704750507383198737144295188694563554746624566814216772997099362885500654052344413488851537978379805957264421041223298578653468797564835926026200883827827317072193386299999589093739848812854179393568626574969185696084176174264578776457476 (-3331595085215672961849/826000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_8 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3501978980794947652803608339163701563479359056647182055835531555777606719453984689956015448949780142962551157754443558341151785222001842164927039702815154078801894793526826541934357957413621185631779197152944882959877733006445151599432276539564292 (-4164552011725694009847/1032500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_9 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3501879142906974321795107952633320629080504577540376296389134353218688636737018702233737632163484419486050973322698299034971829136599047198438577289189785656928049065127685520679963495664053588772748655973819240025744487509529639044284026433241219 (-16657733258329906631367/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_10 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3502042535307511189472342212430975689653798994082980572577078084961167445841853183923703569705677950469093050449799913951151600570969289404723995088427909999592527026539264486836234104816091919633189655817081005719629667831632490171477778090872963 (-16658510354028228131169/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_11 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3501960409332874993398152771000602806605229324579772702581075825101454758926306508375082148107701125633785630424711363084475010602837873412624335262331032857899137884313850113778888854807337938396658323523740341682882601344407442452904142588113027 (-16658119767989771904633/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_12 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3502025396426664178168637656532085018258205589322231122262247897874164570198027807927245040713875933029452126170677747921062217767214757626993172120702733686408773568364953562773923654592628326279830470108163996874319244763883638903292920190165252 (-1665842930811319192437/413000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_13 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3502132813971669001331042609887221005868203443705061950361577248429239136777018718168888583347813546872532753940460916266477053877457562241909114082959003213844948500963483396635588795177760181079503910508354404065141084625517238270733702178234628 (-16658939965955066603169/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_14 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3502077854946460745998036389427633225299169110129304211165778456036890457824223603336193020668786633244213102312692559467005181340852279197135071220097879135726583126963685360240280879908734010233070665708859408219644786607801749371202175372845316 (-16658678819845793229831/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_15 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3497254249771418942866013079135881641081961598543679575793163583547437939425182061139882588303625336898001928128793951119997420036988490647405242990328758873453884046894158241749378551984500399015556546834450889234703780350797631994947150142726401 (-16635733875547005421443/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_16 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3501353411644032094557697948532138693389786154004023556271131062801523124087931103240963507780492951635442064905918696343979140818428917255831154072037205847309662334627020014748940919826798471291867298775160168218684514266700676369252163678331137 (-16655232409733737231443/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_17 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3496962602280774486835626140854488411615994358155302954124478222473172817986929603012330364410872085216518021894950837744157335470339388694932335553843099718177900371367398319111271592859548657516022638770749825258673604744748194596234227396075777 (-83171731228602266781/20650000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_18 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3501456635633085041609260420122710177997986531671190553850069398164540290854832949618521644025656661540061880345163393842358362879492666086458497712426922484249137270039371157356002340584071247481357957342135349257769084974282626128014634078118016 (-8327861734692633991443/2065000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_19 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3500313930706581597805157099518615211939129545993212488085807583054689040069162779602780360702533405080237601193141040538987155728861539113694868927731862225369430047294641355604743215330302988208179931790406816091970713402833693040677422211965056 (-16650288200443494833757/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_20 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3498832094733530975648161116521643491202611023091356255922378402951545102780104598177347922704958729705641837094444233449576459179004519078213970802091652292078690867414398132866007285868560582195666874704543168391893552266629727700780808264966406 (-16643239430105663765757/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_21 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3501522508322541117295028509573834222824415122232589770151707579783541689772132675519037749383038396586576084755870532042830613695137121689509326910362646809748584389327182765907381171099941142147659929267639842853805120422268833771998336835346689 (-16656036944277048453243/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_22 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3501364637871455910213921665320532486166594897103034682975901445634636883038992179128120160012898695437183658208932606952745059870628850207206318956998987843294981474297181078233034899287865346673909623246497538799613472337521171869077488221511942 (-16655286035067696825357/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_23 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3500988989027116516917775128213623505951779789585173262571131459578084610533623437976251287558580048226116809122686488698492095955276639337716094809491677575952807358986727545514087562222956957830772869644050332098148991251183856613689674827260167 (-16653499089930935657757/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_24 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3501485704008503402515185385247045078109195908708341933304288739789845909287077040455798598145905737330329654073435191508614626843875790488819575315658898209810248201947986557034963768319986267046050242892373423877277373556190023087772414407331970 (-83279308767264997659/20650000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_25 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3500089927096727037396711145720848785838233650444072938829177464439872009993977342941173263113970212561895176219224353502366921610307600976633632643289837567635076578005752429466427497887078960198223294560162288716015771720938158439156705091162242 (-83246111904045871437/20650000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_26 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3499510434967419825149960065280962900860412520560155467295418665900454729169719912969552841071100142155115893849672764961560060393674929844776201544726212829316743125128661003560045194701002948477280474974126211509260853121639996617057954258198658 (-16646465897764205787/4130000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560901_27 : ReplayLeaf 183 12 := (decodeReplayLeaf 16 3495487017571254652816165596791116099204908448295379837237714892822735378832681703517618329926044780717260791472591353823464064687973511121285811452260420103510509910799831113285219260376129336528349732118950053131355079733589640575915578742001794 (-16627327412651493380643/4130000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560901 : ChartTree 183 12 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560901_0)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560901_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560901_2)))
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560901_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560901_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560901_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560901_6)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560901_7)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560901_8)))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560901_9)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560901_10)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560901_11)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560901_12)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560901_13)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560901_14)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560901_15))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560901_16)
              (.leaf leaf_relativeHlawka320Band0BoxCap560901_17)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560901_18)
              (.leaf leaf_relativeHlawka320Band0BoxCap560901_19))
            (.leaf leaf_relativeHlawka320Band0BoxCap560901_20)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560901_21)
          (.leaf leaf_relativeHlawka320Band0BoxCap560901_22)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560901_23))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560901_24)
          (.leaf leaf_relativeHlawka320Band0BoxCap560901_25))
        (.leaf leaf_relativeHlawka320Band0BoxCap560901_26))
      (.leaf leaf_relativeHlawka320Band0BoxCap560901_27))

private def supportIndex_relativeHlawka320Band0BoxCap560901 {n : ℕ} (start : ℕ) (h : start+n≤183)
    (j : Fin n) : Fin 183 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560901_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560901.support (supportIndex_relativeHlawka320Band0BoxCap560901 0 (by decide) j)).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560901_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560901.support (supportIndex_relativeHlawka320Band0BoxCap560901 64 (by decide) j)).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560901_through183 : ∀ j : Fin 55, ((model_relativeHlawka320Band0BoxCap560901.support (supportIndex_relativeHlawka320Band0BoxCap560901 128 (by decide) j)).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560901 : ∀ j, ((model_relativeHlawka320Band0BoxCap560901.support j).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560901 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560901_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560901 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560901_through128 a
    rwa [hEq] at hValid
  by_cases ht183 : j.val<183
  · let a : Fin 55 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560901 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560901_through183 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560901_0_valid : leaf_relativeHlawka320Band0BoxCap560901_0.Valid model_relativeHlawka320Band0BoxCap560901 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560901_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_1_valid : leaf_relativeHlawka320Band0BoxCap560901_1.Valid model_relativeHlawka320Band0BoxCap560901 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560901_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_2_valid : leaf_relativeHlawka320Band0BoxCap560901_2.Valid model_relativeHlawka320Band0BoxCap560901 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560901_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_3_valid : leaf_relativeHlawka320Band0BoxCap560901_3.Valid model_relativeHlawka320Band0BoxCap560901 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560901_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_4_valid : leaf_relativeHlawka320Band0BoxCap560901_4.Valid model_relativeHlawka320Band0BoxCap560901 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560901_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_5_valid : leaf_relativeHlawka320Band0BoxCap560901_5.Valid model_relativeHlawka320Band0BoxCap560901 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560901_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_6_valid : leaf_relativeHlawka320Band0BoxCap560901_6.Valid model_relativeHlawka320Band0BoxCap560901 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560901_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_7_valid : leaf_relativeHlawka320Band0BoxCap560901_7.Valid model_relativeHlawka320Band0BoxCap560901 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560901_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_8_valid : leaf_relativeHlawka320Band0BoxCap560901_8.Valid model_relativeHlawka320Band0BoxCap560901 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560901_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_9_valid : leaf_relativeHlawka320Band0BoxCap560901_9.Valid model_relativeHlawka320Band0BoxCap560901 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560901_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_10_valid : leaf_relativeHlawka320Band0BoxCap560901_10.Valid model_relativeHlawka320Band0BoxCap560901 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560901_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_11_valid : leaf_relativeHlawka320Band0BoxCap560901_11.Valid model_relativeHlawka320Band0BoxCap560901 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560901_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_12_valid : leaf_relativeHlawka320Band0BoxCap560901_12.Valid model_relativeHlawka320Band0BoxCap560901 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560901_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_13_valid : leaf_relativeHlawka320Band0BoxCap560901_13.Valid model_relativeHlawka320Band0BoxCap560901 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560901_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_14_valid : leaf_relativeHlawka320Band0BoxCap560901_14.Valid model_relativeHlawka320Band0BoxCap560901 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560901_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_15_valid : leaf_relativeHlawka320Band0BoxCap560901_15.Valid model_relativeHlawka320Band0BoxCap560901 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560901_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_16_valid : leaf_relativeHlawka320Band0BoxCap560901_16.Valid model_relativeHlawka320Band0BoxCap560901 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560901_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_17_valid : leaf_relativeHlawka320Band0BoxCap560901_17.Valid model_relativeHlawka320Band0BoxCap560901 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560901_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_18_valid : leaf_relativeHlawka320Band0BoxCap560901_18.Valid model_relativeHlawka320Band0BoxCap560901 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560901_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_19_valid : leaf_relativeHlawka320Band0BoxCap560901_19.Valid model_relativeHlawka320Band0BoxCap560901 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560901_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_20_valid : leaf_relativeHlawka320Band0BoxCap560901_20.Valid model_relativeHlawka320Band0BoxCap560901 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560901_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_21_valid : leaf_relativeHlawka320Band0BoxCap560901_21.Valid model_relativeHlawka320Band0BoxCap560901 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560901_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_22_valid : leaf_relativeHlawka320Band0BoxCap560901_22.Valid model_relativeHlawka320Band0BoxCap560901 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560901_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_23_valid : leaf_relativeHlawka320Band0BoxCap560901_23.Valid model_relativeHlawka320Band0BoxCap560901 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560901_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_24_valid : leaf_relativeHlawka320Band0BoxCap560901_24.Valid model_relativeHlawka320Band0BoxCap560901 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560901_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_25_valid : leaf_relativeHlawka320Band0BoxCap560901_25.Valid model_relativeHlawka320Band0BoxCap560901 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560901_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_26_valid : leaf_relativeHlawka320Band0BoxCap560901_26.Valid model_relativeHlawka320Band0BoxCap560901 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560901_26 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560901_27_valid : leaf_relativeHlawka320Band0BoxCap560901_27.Valid model_relativeHlawka320Band0BoxCap560901 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560901) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560901_27 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560901 : tree_relativeHlawka320Band0BoxCap560901.Valid model_relativeHlawka320Band0BoxCap560901 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560901_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560901_1_valid,leaf_relativeHlawka320Band0BoxCap560901_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560901_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560901_4_valid,leaf_relativeHlawka320Band0BoxCap560901_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560901_6_valid,⟨leaf_relativeHlawka320Band0BoxCap560901_7_valid,leaf_relativeHlawka320Band0BoxCap560901_8_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560901_9_valid,⟨leaf_relativeHlawka320Band0BoxCap560901_10_valid,leaf_relativeHlawka320Band0BoxCap560901_11_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560901_12_valid,⟨leaf_relativeHlawka320Band0BoxCap560901_13_valid,leaf_relativeHlawka320Band0BoxCap560901_14_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560901_15_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560901_16_valid,leaf_relativeHlawka320Band0BoxCap560901_17_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560901_18_valid,leaf_relativeHlawka320Band0BoxCap560901_19_valid⟩,leaf_relativeHlawka320Band0BoxCap560901_20_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560901_21_valid,leaf_relativeHlawka320Band0BoxCap560901_22_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560901_23_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560901_24_valid,leaf_relativeHlawka320Band0BoxCap560901_25_valid⟩,leaf_relativeHlawka320Band0BoxCap560901_26_valid⟩,leaf_relativeHlawka320Band0BoxCap560901_27_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560901 (p : ℝ) (hpa : (413/128 : ℝ)≤p) (hpb : p≤(1033/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (24207613/20650000 : ℝ) (59077707/25812500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560901.orders model_relativeHlawka320Band0BoxCap560901.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560901,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560901.orders model_relativeHlawka320Band0BoxCap560901.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560901.orders model_relativeHlawka320Band0BoxCap560901.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560901.caps j).Valid (413/128 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560900_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560900_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560900_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560900_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560900_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560900_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560901_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560901_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560900_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560900_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560901_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560900_6_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560901.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560901.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560901,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560901.signs i (model_relativeHlawka320Band0BoxCap560901.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560901 p (413/128 : ℝ) (1033/320:ℚ) (1033/713:ℚ) supportGridRelative1033d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1033d320n128,support_relativeHlawka320Band0BoxCap560901,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560901 valid_relativeHlawka320Band0BoxCap560901
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (413/128 : ℝ)≤p) (hb : p≤(1033/320 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (24207613/20650000 : ℝ) (59077707/25812500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560900 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560901 p ha hb X h he ht

#print axioms solution
