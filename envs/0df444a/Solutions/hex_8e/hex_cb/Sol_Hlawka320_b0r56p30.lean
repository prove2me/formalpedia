-- Prove2me | solution 1 for Hlawka320.b0r56p30
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:42:23.569125+00:00
-- url     : https://prove2.me/submissions/be83bc4f-1527-4ca9-9388-85e32faa370f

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

def gridExponentsRelative1027d320n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113686040300, 10113686040303), (10227771669564, 10227771669567), (10342255202299, 10342255202302),
  (10457134972958, 10457134972961), (10572409335553, 10572409335556), (10688076663277, 10688076663280), (10804135348145, 10804135348148),
  (10920583800631, 10920583800634), (11037420449327, 11037420449330), (11154643740602, 11154643740605), (11272252138277, 11272252138280),
  (11390244123301, 11390244123304), (11508618193440, 11508618193443), (11627372862973, 11627372862976), (11746506662397, 11746506662400),
  (11866018138134, 11866018138137), (11985905852251, 11985905852254), (12106168382186, 12106168382189), (12226804320475, 12226804320478),
  (12347812274496, 12347812274499), (12469190866208, 12469190866211), (12590938731903, 12590938731906), (12713054521963, 12713054521966),
  (12835536900622, 12835536900625), (12958384545731, 12958384545734), (13081596148536, 13081596148539), (13205170413450, 13205170413453),
  (13329106057840, 13329106057843), (13453401811814, 13453401811817), (13578056418017, 13578056418020), (13703068631422, 13703068631425),
  (13828437219138, 13828437219141), (13954160960215, 13954160960218), (14080238645454, 14080238645457), (14206669077222, 14206669077225),
  (14333451069271, 14333451069274), (14460583446563, 14460583446566), (14588065045093, 14588065045096), (14715894711722, 14715894711725),
  (14844071304011, 14844071304014), (14972593690058, 14972593690061), (15101460748338, 15101460748341), (15230671367548, 15230671367551),
  (15360224446457, 15360224446460), (15490118893751, 15490118893754), (15620353627892, 15620353627895), (15750927576974, 15750927576977),
  (15881839678579, 15881839678582), (16013088879644, 16013088879647), (16144674136322, 16144674136325), (16276594413854, 16276594413857),
  (16408848686436, 16408848686439), (16541435937094, 16541435937097), (16674355157561, 16674355157564), (16807605348151, 16807605348154),
  (16941185517642, 16941185517645), (17075094683160, 17075094683163), (17209331870059, 17209331870062), (17343896111814, 17343896111817),
  (17478786449906, 17478786449909), (17614001933717, 17614001933720), (17749541620420, 17749541620423), (17885404574875, 17885404574878),
  (18021589869528, 18021589869531), (18158096584309, 18158096584312), (18294923806535, 18294923806538), (18432070630809, 18432070630812),
  (18569536158929, 18569536158932), (18707319499790, 18707319499793), (18845419769298, 18845419769301), (18983836090273, 18983836090276),
  (19122567592366, 19122567592369), (19261613411968, 19261613411971), (19400972692127, 19400972692130), (19540644582461, 19540644582464),
  (19680628239081, 19680628239084), (19820922824503, 19820922824506), (19961527507572, 19961527507575), (20102441463386, 20102441463389),
  (20243663873213, 20243663873216), (20385193924419, 20385193924422), (20527030810396, 20527030810399), (20669173730481, 20669173730484),
  (20811621889895, 20811621889898), (20954374499661, 20954374499664), (21097430776542, 21097430776545), (21240789942972, 21240789942975),
  (21384451226985, 21384451226988), (21528413862152, 21528413862155), (21672677087515, 21672677087518), (21817240147523, 21817240147526),
  (21962102291968, 21962102291971), (22107262775926, 22107262775929), (22252720859692, 22252720859695), (22398475808726, 22398475808729),
  (22544526893585, 22544526893588), (22690873389874, 22690873389877), (22837514578183, 22837514578186), (22984449744034, 22984449744037),
  (23131678177823, 23131678177826), (23279199174767, 23279199174770), (23427012034851, 23427012034854), (23575116062774, 23575116062777),
  (23723510567896, 23723510567899), (23872194864189, 23872194864192), (24021168270186, 24021168270189), (24170430108928, 24170430108931),
  (24319979707921, 24319979707924), (24469816399084, 24469816399087), (24619939518701, 24619939518704), (24770348407375, 24770348407378),
  (24921042409985, 24921042409988), (25072020875635, 25072020875638), (25223283157613, 25223283157616), (25374828613348, 25374828613351),
  (25526656604361, 25526656604364), (25678766496229, 25678766496232), (25831157658538, 25831157658541), (25983829464844, 25983829464847),
  (26136781292631, 26136781292634), (26290012523269, 26290012523272), (26443522541979, 26443522541982), (26597310737789, 26597310737792),
  (26751376503496, 26751376503499), (26905719235630, 26905719235633), (27060338334416, 27060338334419), (27215233203735, 27215233203738),
  (27370403251090, 27370403251093)
]

def supportGridRelative1027d320n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative1027d320n128[i.val]!⟩

theorem supportGridValidRelative1027d320n128 : supportGridRelative1027d320n128.Valid (1027/707:ℚ) (1027/707:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2053/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1206014267269/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (836168112981/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6206014267269/5000000000000 : ℝ) ^ (2053/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6206014267269/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(2053/640:ℚ)) ⟨6206014267269, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (28168729521/20000000000 : ℝ) ^ (2053/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(28168729521/20000000000:ℚ)) (y:=(3:ℚ)) (p:=(2053/640:ℚ)) ⟨28168729521, 20000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2053/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119665253/102650000:ℚ),(295589667/128312500:ℚ),(709413/1000000:ℚ),(1206014267269/5000000000000:ℚ),(836168112981/5000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560300_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1000000000203/1000000000000:ℚ),(34219/50000000:ℚ),(63209/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560300_0_valid : cap_relativeHlawka320Band0BoxCap560300_0.Valid (2053/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560300_0) (p:=(2053/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12678172343/10000000000000:ℚ)⟩,⟨(343043249/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(343043249/2500000000000:ℚ),(12678172343/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560300_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(63209/20000000:ℚ),(63209/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560300_1_valid : cap_relativeHlawka320Band0BoxCap560300_1.Valid (2053/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560300_1) (p:=(2053/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12678172343/10000000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(12678172343/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560300_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(499845246039/500000000000:ℚ),(563651/100000000:ℚ),(63203/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560300_2_valid : cap_relativeHlawka320Band0BoxCap560300_2.Valid (2053/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560300_2) (p:=(2053/640:ℚ)) (caps:=![⟨(343043249/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(343043249/2500000000000:ℚ),(12678172343/10000000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(12678172343/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560300_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(499845246039/500000000000:ℚ),(563651/100000000:ℚ),(4277/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560300_3_valid : cap_relativeHlawka320Band0BoxCap560300_3.Valid (2053/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560300_3) (p:=(2053/640:ℚ)) (caps:=![⟨(343043249/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(343043249/2500000000000:ℚ),(343043249/2500000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(343043249/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560300_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9993810463669/10000000000000:ℚ),(281799/50000000:ℚ),(281799/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560300_4_valid : cap_relativeHlawka320Band0BoxCap560300_4.Valid (2053/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560300_4) (p:=(2053/640:ℚ)) (caps:=![⟨(343043249/2500000000000:ℚ),(343043249/2500000000000:ℚ)⟩,⟨(343043249/2500000000000:ℚ),(12678172343/10000000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(343043249/2500000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(12678172343/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560300_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4985765160933/5000000000000:ℚ),(315769/100000000:ℚ),(2593619/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560300_5_valid : cap_relativeHlawka320Band0BoxCap560300_5.Valid (2053/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560300_5) (p:=(2053/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12678172343/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(58569894049/5000000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(12678172343/10000000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(58569894049/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560300_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(63209/20000000:ℚ),(90927/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560300_6_valid : cap_relativeHlawka320Band0BoxCap560300_6.Valid (2053/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560300_6) (p:=(2053/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(58569894049/5000000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(58569894049/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560300_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9971530319109/10000000000000:ℚ),(2593619/100000000:ℚ),(1453571/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560300_7_valid : cap_relativeHlawka320Band0BoxCap560300_7.Valid (2053/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560300_7) (p:=(2053/640:ℚ)) (caps:=![⟨(12678172343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(58569894049/5000000000000:ℚ)⟩,⟨(58569894049/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(58569894049/5000000000000:ℚ),(58569894049/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560300_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(90927/6250000:ℚ),(90927/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560300_8_valid : cap_relativeHlawka320Band0BoxCap560300_8.Valid (2053/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560300_8) (p:=(2053/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(58569894049/5000000000000:ℚ)⟩,⟨(58569894049/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(58569894049/5000000000000:ℚ),(58569894049/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560300_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4985765160933/5000000000000:ℚ),(2593619/100000000:ℚ),(315769/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560300_9_valid : cap_relativeHlawka320Band0BoxCap560300_9.Valid (2053/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560300_9) (p:=(2053/640:ℚ)) (caps:=![⟨(12678172343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(12678172343/10000000000000:ℚ)⟩,⟨(58569894049/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(58569894049/5000000000000:ℚ),(12678172343/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560300_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(90927/6250000:ℚ),(63209/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560300_10_valid : cap_relativeHlawka320Band0BoxCap560300_10.Valid (2053/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560300_10) (p:=(2053/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12678172343/10000000000000:ℚ)⟩,⟨(58569894049/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(58569894049/5000000000000:ℚ),(12678172343/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560300_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9971530319109/10000000000000:ℚ),(1453571/100000000:ℚ),(2593619/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560300_11_valid : cap_relativeHlawka320Band0BoxCap560300_11.Valid (2053/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560300_11) (p:=(2053/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12678172343/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(58569894049/5000000000000:ℚ)⟩,⟨(58569894049/5000000000000:ℚ),(12678172343/10000000000000:ℚ)⟩,⟨(58569894049/5000000000000:ℚ),(58569894049/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560300 : ChartReplay 128 94 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1027d320n128 (by decide) (1027/707:ℚ) 841317469615459591705152123455036343475997516994432423166617637761213276024294705097345831696778366269522564995288196756388366387898274126048395934748331741181394112197503023516229274268400267788086107837030881905749709255508817944478723778655041823059822500449765894136590056922932643649943219262902751968021784552552079601929154270629291960286399499701741079145831516296259971493876778810593373249720351673120540913640158492416622618212717553596223050748399679529762430909919718541984633952554370084185970094949181513545042965997453154822661409950021915503694426411470716036062572215038937265226414782203711707841939373412083886959964381200416676902961435362082633308449054990502450685470931530279080908351139082278090221293932905925814256249957924428839030817696050420287595436045012163915470223838904352233085187043489684587874983712039222814160166473729557223021152195843706094612507325225137239000881445531568988265296666480106999907664374988790872227648736948752084999452380407562088655957935368030928683190942299491826412010131601750974800470315176109989887668423254089330950491554504696849969369557707628261274112497345167168994904853367855439443914406160890100119064912764021409836655311505334126364842166594586931266522703459309676475754667813571213499030757988309494452707935194894738748763937679242959732554560345868609468719654359516277776668707117342503443956250022678090794712874349206635152417955126926628781200639234573781175130657107863493410356994082745284996852253820990656697074847727300054341128167359618037009286925411182561341507959848112988388937363999548820687480006938282136421274953672119274389610423051520087117652348467210731646871728947467696119204302209950631780324265567592000074131227872678990999623109733094633557010536819306965554875154050964047682206888345222018249097286542352714051230152312481170921479639903936578876901786817361180955044119687901781790753098780850239269829022437753842287786342303841988927332858039531441271830468875656733978153653593188643902164538778095177981563660570243067941865631496727442505047074643721429536853405906599843960514737539401910489321313783436118586158890865874359836319568174026659342712852551739798957049329790439926219570023758502062123641335311015654102556373066360317171316135061360629735983523876699700640639990604338596096456256213842886466105223444332431446128923558611012366946173544614383956362918152230174132440589772922057756731984454866060785 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560300_0,cap_relativeHlawka320Band0BoxCap560300_1,cap_relativeHlawka320Band0BoxCap560300_2,cap_relativeHlawka320Band0BoxCap560300_3,cap_relativeHlawka320Band0BoxCap560300_4,cap_relativeHlawka320Band0BoxCap560300_5,cap_relativeHlawka320Band0BoxCap560300_6,cap_relativeHlawka320Band0BoxCap560300_7,cap_relativeHlawka320Band0BoxCap560300_8,cap_relativeHlawka320Band0BoxCap560300_9,cap_relativeHlawka320Band0BoxCap560300_10,cap_relativeHlawka320Band0BoxCap560300_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560300_0 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3468066110562605874882490206452399914713006644598575709650806745982688550062600605274975586716289576583824054739550846166293937909884645827316316930488213806242137286679770778185030619195827811557124093396379009487556083024023450488096927330304129 (-4100256455269688734654689/1026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_1 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3468096220815278708195716316967645589442598595689427920647968438280907345813945740214567587759725857199057207116297918625700808191606085088843619617492442468773686248215168731913675349557864581908700346232979881277935423776770556199822803609997441 (-205014606733203309672711/51325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_2 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3468135655869386370112522154790949764563664582778555931076879705663776529436457407856504640895174327841072410300966391372528443310883399399167936719281119941875119804574447730286769088754546798806644571385505311534156044180010468552130958248071426 (-410033873638508452378953/102650000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_3 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3467915429064581125527651037170507555567691359864196308975625679488933231672927383724741185705476329911192232845227241488810286886884614310482672776816511080552832531017854565665556799372049506266621951028767175033466429387827198797026536300597379 (-205003914558361808705211/51325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_4 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3468111093613095957019826510828010516021960902259566620286076516643369172839939501654439859964304141914166488593783253618741991733124309162196452265853964478708393549375703077697577965470751131806980627739479782028061327434995817788374117184917764 (-4100309660203663370125551/1026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_5 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3467952545941795547881282043492826084575181497419778062916390084172108787159342902842002780590541109446756888967823155239108108135159104876064384558445081943999701378219106192260793295344547728348678019249728043964407685205569193078918261922746499 (-131203912898756519349/32848000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_6 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3468113802493959735250236232620441330277128365214783556608522108837835256040765820564194287437324109598928952551817554279697534397135813951901289519161766173473462376522106537495338610375591838863297519074562241632789836564184394667017165454921988 (-410031281386121060471469/102650000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_7 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3468005890057258748435764209989282345033374847759085184417358889421684215726191000502754806057473023625815187438356065537780035301412996005138413737832059876331736235847257329518764065361841721918430155388749474604971952518471495289986333871206531 (-102504632012943602236461/25662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_8 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3468197256862095880867004669385605681243962496721982313889165035993459794482065290419591666499016262527210764386099642869511118441800320676333936865241580456836034625474549315123855151484930439841728035680740880962124690989414156920041350584291588 (-82008231575606256303/20530000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_9 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3461408384667620570327213347379031768579730261763522028221020256635399006415096480913236977014759008999533092056839385384788024678422783708657586190905511172463797983792236499192743726038357607331837124506283530624540716899676218760091282332143873 (-15985879464981449170707/4009765625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_10 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3462718597409817981454136327339847498460202645505604906496816377889246170387382213708496484098033709199961797017946865828134301304842604072710059069104366003503975221615206947027477137970037282082201971769688589711347954469242616165295345714045058 (-2558708874190420329/641562500000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_11 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3467219272729630006323768887271290657148382081256448252703201175675836780617608389221468939554224459157991309688364605597193416130220105900119240265360577025686357078436076025534214509893184603508216177631456905161883296589316683159993771637657730 (-2049627616639564492652817/513250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_12 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3466823828217442772240535777399445295285154746529660392360492241363491761587792868522759822451015778125935459706349113443543779024015358866870341667277032366512017730928386053178137769893677242460059799377141960685200531858531074870935311665287430 (-4098787831435892896877139/1026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_13 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3467824759696452636548296767397621282116827629001782412343118263359809284693635155078011505123026865991566776405704295610006673089540341957869784860539657161967057379783327741524245318533320280138366811235909334451670566089099848227695080676217094 (-4099971186603199371859641/1026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_14 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3467842653938310327119109418551244669195785544039542750149334605935739422363706159844180655204552036488752083871455080346759129012546582097488644825610124124139470921736656745003394393743620651357752387044113275705588733346108589130011056704286848 (-4099992245161196669027139/1026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_15 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3461117596725711336965698712664904096736220548367233446819690449506518798007827496756069773623279787730652084886513461885306582411536727073306103073508485272794743805727456758851233769472228690545282854594935518518829523983512272299839948713742464 (-63938145929284467678891/16039062500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_16 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3463667356885277577467627001967897883429974461885027435924762384427068763329932803403086667850848568609029018659476093868757620751746905046169785641273975215118187019316360626487507865981486906847418766607898526515077660229011248289440775483117831 (-2047527940346162166440763/513250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_17 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3462347480731538029477494196367353954699105917838868457736867973226002649486675910803264597347458729954803062933965399653019982961859864360845864026122102818481227052965775230914358209165234154179592023289678224851098041732085256926151117690486912 (-2046747687121356538834641/513250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560300_18 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3466963882567464054749684291053451211851479917627639916510865300898085992844180664181689510924734554121620723394745566686154161105289827111800566373788437660061759499643663043001980756687283909519286410876527250265471625300650290462400117966028928 (-4098953286349495808233749/1026500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560300 : ChartTree 94 12 :=
  .split 0 false
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.split 1 true
            (.split 2 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560300_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560300_1))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560300_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560300_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560300_4)))
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560300_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560300_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560300_7)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560300_8)))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560300_9))
            (.leaf leaf_relativeHlawka320Band0BoxCap560300_10))
          (.leaf leaf_relativeHlawka320Band0BoxCap560300_11))
        (.leaf leaf_relativeHlawka320Band0BoxCap560300_12))
      (.leaf leaf_relativeHlawka320Band0BoxCap560300_13))
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560300_14)
            (.leaf leaf_relativeHlawka320Band0BoxCap560300_15))
          (.leaf leaf_relativeHlawka320Band0BoxCap560300_16))
        (.leaf leaf_relativeHlawka320Band0BoxCap560300_17))
      (.leaf leaf_relativeHlawka320Band0BoxCap560300_18))

private def supportIndex_relativeHlawka320Band0BoxCap560300 {n : ℕ} (start : ℕ) (h : start+n≤94)
    (j : Fin n) : Fin 94 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560300_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560300.support (supportIndex_relativeHlawka320Band0BoxCap560300 0 (by decide) j)).witness).Valid supportGridRelative1027d320n128 (1027/707:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560300_through94 : ∀ j : Fin 30, ((model_relativeHlawka320Band0BoxCap560300.support (supportIndex_relativeHlawka320Band0BoxCap560300 64 (by decide) j)).witness).Valid supportGridRelative1027d320n128 (1027/707:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560300 : ∀ j, ((model_relativeHlawka320Band0BoxCap560300.support j).witness).Valid supportGridRelative1027d320n128 (1027/707:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560300 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560300_through64 a
    rwa [hEq] at hValid
  by_cases ht94 : j.val<94
  · let a : Fin 30 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560300 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560300_through94 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560300_0_valid : leaf_relativeHlawka320Band0BoxCap560300_0.Valid model_relativeHlawka320Band0BoxCap560300 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560300_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_1_valid : leaf_relativeHlawka320Band0BoxCap560300_1.Valid model_relativeHlawka320Band0BoxCap560300 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560300_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_2_valid : leaf_relativeHlawka320Band0BoxCap560300_2.Valid model_relativeHlawka320Band0BoxCap560300 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560300_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_3_valid : leaf_relativeHlawka320Band0BoxCap560300_3.Valid model_relativeHlawka320Band0BoxCap560300 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560300_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_4_valid : leaf_relativeHlawka320Band0BoxCap560300_4.Valid model_relativeHlawka320Band0BoxCap560300 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560300_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_5_valid : leaf_relativeHlawka320Band0BoxCap560300_5.Valid model_relativeHlawka320Band0BoxCap560300 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560300_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_6_valid : leaf_relativeHlawka320Band0BoxCap560300_6.Valid model_relativeHlawka320Band0BoxCap560300 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560300_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_7_valid : leaf_relativeHlawka320Band0BoxCap560300_7.Valid model_relativeHlawka320Band0BoxCap560300 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560300_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_8_valid : leaf_relativeHlawka320Band0BoxCap560300_8.Valid model_relativeHlawka320Band0BoxCap560300 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560300_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_9_valid : leaf_relativeHlawka320Band0BoxCap560300_9.Valid model_relativeHlawka320Band0BoxCap560300 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560300_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_10_valid : leaf_relativeHlawka320Band0BoxCap560300_10.Valid model_relativeHlawka320Band0BoxCap560300 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560300_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_11_valid : leaf_relativeHlawka320Band0BoxCap560300_11.Valid model_relativeHlawka320Band0BoxCap560300 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560300_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_12_valid : leaf_relativeHlawka320Band0BoxCap560300_12.Valid model_relativeHlawka320Band0BoxCap560300 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560300_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_13_valid : leaf_relativeHlawka320Band0BoxCap560300_13.Valid model_relativeHlawka320Band0BoxCap560300 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560300_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_14_valid : leaf_relativeHlawka320Band0BoxCap560300_14.Valid model_relativeHlawka320Band0BoxCap560300 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560300_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_15_valid : leaf_relativeHlawka320Band0BoxCap560300_15.Valid model_relativeHlawka320Band0BoxCap560300 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560300_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_16_valid : leaf_relativeHlawka320Band0BoxCap560300_16.Valid model_relativeHlawka320Band0BoxCap560300 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560300_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_17_valid : leaf_relativeHlawka320Band0BoxCap560300_17.Valid model_relativeHlawka320Band0BoxCap560300 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560300_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560300_18_valid : leaf_relativeHlawka320Band0BoxCap560300_18.Valid model_relativeHlawka320Band0BoxCap560300 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560300) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560300_18 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560300 : tree_relativeHlawka320Band0BoxCap560300.Valid model_relativeHlawka320Band0BoxCap560300 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560300_0_valid,leaf_relativeHlawka320Band0BoxCap560300_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560300_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560300_3_valid,leaf_relativeHlawka320Band0BoxCap560300_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560300_5_valid,leaf_relativeHlawka320Band0BoxCap560300_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560300_7_valid,leaf_relativeHlawka320Band0BoxCap560300_8_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560300_9_valid⟩,leaf_relativeHlawka320Band0BoxCap560300_10_valid⟩,leaf_relativeHlawka320Band0BoxCap560300_11_valid⟩,leaf_relativeHlawka320Band0BoxCap560300_12_valid⟩,leaf_relativeHlawka320Band0BoxCap560300_13_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560300_14_valid,leaf_relativeHlawka320Band0BoxCap560300_15_valid⟩,leaf_relativeHlawka320Band0BoxCap560300_16_valid⟩,leaf_relativeHlawka320Band0BoxCap560300_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560300_18_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560300 (p : ℝ) (hpa : (2053/640 : ℝ)≤p) (hpb : p≤(1027/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119665253/102650000 : ℝ) (295589667/128312500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560300.orders model_relativeHlawka320Band0BoxCap560300.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560300,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560300.orders model_relativeHlawka320Band0BoxCap560300.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560300.orders model_relativeHlawka320Band0BoxCap560300.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560300.caps j).Valid (2053/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560300_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_11_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560300.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560300.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560300,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560300.signs i (model_relativeHlawka320Band0BoxCap560300.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560300 p (2053/640 : ℝ) (1027/320:ℚ) (1027/707:ℚ) supportGridRelative1027d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1027d320n128,support_relativeHlawka320Band0BoxCap560300,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560300 valid_relativeHlawka320Band0BoxCap560300
private def cap_relativeHlawka320Band0BoxCap560301_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1000000000203/1000000000000:ℚ),(63209/20000000:ℚ),(34219/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560301_3_valid : cap_relativeHlawka320Band0BoxCap560301_3.Valid (2053/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560301_3) (p:=(2053/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(343043249/2500000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(343043249/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560301_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(499845246039/500000000000:ℚ),(63203/20000000:ℚ),(563651/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560301_5_valid : cap_relativeHlawka320Band0BoxCap560301_5.Valid (2053/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560301_5) (p:=(2053/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(343043249/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12678172343/10000000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(343043249/2500000000000:ℚ)⟩,⟨(12678172343/10000000000000:ℚ),(12678172343/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560301_7 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(499845246039/500000000000:ℚ),(4277/6250000:ℚ),(563651/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560301_7_valid : cap_relativeHlawka320Band0BoxCap560301_7.Valid (2053/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560301_7) (p:=(2053/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(343043249/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12678172343/10000000000000:ℚ)⟩,⟨(343043249/2500000000000:ℚ),(343043249/2500000000000:ℚ)⟩,⟨(343043249/2500000000000:ℚ),(12678172343/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560301 : ChartReplay 128 185 15 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1027d320n128 (by decide) (1027/707:ℚ) 13468140141604562677534831412666164161345730325379877485738162041100927279187387495269130793044025357554496842084463151696818721752309328194515392617979120645913863491765437796916208042534321156851658715449681097103588526497426774828260384257767813567448686926899977085871091654098599706986967882823037612116765906294098117147707132610078661259025744714561095824570282306116536675487777086597521783439108182386295764811414575571980050734242743768686960403111938463064838127622007508974349889674500327982394067909621635883981958221155219040964117889037586073025863036049238168401813651388785417332420850253197630709818650111922439952706531818407746500266891811878263658979916677529359034907128529686328927000338222795839280700969165495855670900433739963725983092790765135565596508342492002878095088181824170635888134642396021039064075333103594798705823188303885656080210667651198182579592175659468641039983634060676942502851865491829305130016416842490627150111618955627749399973485809385126635529152328319700863190623265852065340201995758215560708953029018533017933571197195341180414999831624088662724404121433995359799285242957791991158845095460084528193673935532240319191482094468063812674470280962986013059059234958583054286483368511899686934327442861151472646506536599278212975456447000432024903080910378816454669043912406692237917659374697449110697120770269967748207477713164001709682492323643447465655074399116027590751665422553861144141086355720832639453868550806875286108294866960837870473334844591922991264282582207249678219520114425205299581841972100063954540536364551474005185721783800285494235390670216335600274706581872022763510074287852252101841571381142083984841990897886851498391973224983978091776216409050582509223314958835034546891390497028235218428160660268820807588025472898238644155899792957860798991452689993590668543172723758242328513639243791743999539784326594406609390897987776299446244752022511950600705963188663429868645496202543667803224709970799511908374633165239089304941982285563601123160686218170477573541438891852328617581610749527335335574904181384353477030963930021974100033602658856263403689127964363047706349845344185402329610983383702539844865024199450596614671668108337130623265136607103101125109020838906212084704319581589988325308916303499944611029650048230217103492394391367585844051273248075135376138966925033828454269685307861399460091753184406084043804463974872169154403422845843065491957656288312859214807367689843506546814539313793816820021667593936704498991639713099964918285874059019292352270025016664902593880134975842594335306087880506871274739007900414887104516392415798404170115679120832752558619354556541683903378205349396622901344543275643943670864894566435257047880922389079445069952684646523250021410391988066579827695167970546015176838465266984584844804125027109320748082757325672258076991726316857866045716885896412219960557894507787010511448945288409293517955314714767365079638789415573178207151494971251197143351486986516534240154941392830014988737125648133290175148712238722322840453137429675011766716040517513760888737454435738074445205179266190790570450917082697008908896698545410986739761264115446345298426043807528358401803211002260236383518952012471707627116067863931497165036166648181777702875014748007333987517338999918073432922742586708248315433858250929716658498882876473945546838626866833936200861314275538832913328802438580953282588751513383834515584569190728405594070688682499447480008742709558236811955001726596131624957365244772970570292828115747909609538095360662569366424652731855927035065402123407110058629169420223762875470451537900043149551586437646794418884413223356476335906701080787449650627730950061645733105526697870191775299655772300138765700720946764832260881930417726420856840135564800879000935443008662215932332623296392953416883743994981504750858646870197224526950512343158552746158430985786390500813103355075778270210867298930900621165277990024946319660514341053453674860842565445528072907269960788159589285790008181039215025174047903920678021789127998867815807894579120907639910493798542328781816015305364392632058012586445487435430726305214938884729650692481806576936067339173582692162061991493766992517405570807289252865579965476106078872142871177212382532686417230623601300054273132996262091789414910310198022990126518522740379924130951714061484392283667657198203399653776976462112997945509821676241059696749867301836384875552183040332309745974213461588496475133008020263436629096060376337436199553730643161965584879881383471325537688250079299165759039317975097682698866598192260897389629816115219034748436227245836324014859378357246618317405844424496988907593589926097572099224447317841324002173660381067904083024619430633781322392463371146252244155148221386295444194201425567538075413022380576 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560300_0,cap_relativeHlawka320Band0BoxCap560300_1,cap_relativeHlawka320Band0BoxCap560300_2,cap_relativeHlawka320Band0BoxCap560301_3,cap_relativeHlawka320Band0BoxCap560300_3,cap_relativeHlawka320Band0BoxCap560301_5,cap_relativeHlawka320Band0BoxCap560300_4,cap_relativeHlawka320Band0BoxCap560301_7,cap_relativeHlawka320Band0BoxCap560300_5,cap_relativeHlawka320Band0BoxCap560300_9,cap_relativeHlawka320Band0BoxCap560300_10,cap_relativeHlawka320Band0BoxCap560300_7,cap_relativeHlawka320Band0BoxCap560300_8,cap_relativeHlawka320Band0BoxCap560300_11,cap_relativeHlawka320Band0BoxCap560300_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560301_0 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3468088667205179338665376288020281442131951995660521017991780512753210484947814221985143393285826970912728313314915209242579141759177956433094917600033968867805507115433570277755086120675528658910725722863698716388793646185959656904834806949040257 (-4100283150513464392804689/1026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_1 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3468032301645676153122584236948475741887023497726778723390029341060252421157131830298168594309746320685990941146852949041916239350165780349538582498682614375623118068078018561488833722859537849683644382959526642642520299733954430174214667480617089 (-410021652059652654331047/102650000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_2 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3468135812150974390061688412926854707933244199805999679526852759022831449719699537715013021285689166245931772023620343824865555992243475789282285464040526190634477545701116683031414644069381956773723275336519852538532041882857048582321045335269505 (-205016945311603321850211/51325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_3 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3468178841681611440296640694601271256247750037543705201755801058675356867398395677212155551389408376076530489353983502047214048568315183806604288744553949636064840772859578125593116634687144180165949954620579506794800751315087327990199796664062210 (-205019487301215142051047/51325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_4 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3467943325328087731297077069920207293536474330172739820516613658636636894476245834401987485787287065459661654966600090645289071379422370865911020851561661746675703865034835768823709453615052935389143856043992748709553140448793686485279392961241219 (-656017813977017620497/164240000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_5 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3468115156934391384493871107922901572169180018622089458301117188051898451012629233169760677480117157839868306135990955593550499235917108714472326587143432366003235637286844800900117210120703225761631726816238394890438994425710661731240781976391942 (-4100314401951016430679771/1026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_6 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3468076659569814210451255238130850541556412366481194965258915509133886890147597507093678653675155965326462406326335351815162547261204149708702805662648918884035685077071534863097583392430819390385597790500152229032700340541443510613697400321417347 (-410026900104077897061891/102650000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_7 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3468199575038988638840278661221270160225838455469962399753522595524797031740384772518905911486813565533378347915380821923548805839590370331030086626638659005175736502525065071548983914260677863160001221279259073209251788347568731810131094352646406 (-4100414243174812556875551/1026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_8 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3467828979299336481675528575769070562691121213615201880993992607023434072431365903031198074907660911589472736399855223527676271285758268996229556453439362112344693463858423704666281142309780324176930058896639345648113508396065230973700161573544067 (-102499404670157541695211/25662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_9 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3468009380346063072669595887931763587954569656804024498519122325524697905933882556757202722008424369023677412358618582361687691115259221430060032366171724729699670726600522037305861121893388287499134940763358565136812341704533368945791693334319235 (-4100189458341629887123521/1026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_10 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3467898993450881814403993500434869934865851078902037700725029440774747206030487861483513120075430391082095609691350953266902896684746956885291429370674691120139397465156277405142107091315476221298915232106331174519458464714422581955420857340956803 (-205002944754226964780211/51325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_11 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3467973539768486257791236904820931004419085031578467267850105419520032075629799075087905368953708370453922156024361017784160532883032290424845740471774410466301494926871474131778767938860175668808643680454334987257382747493696593760724288134926598 (-205007356777063906055211/51325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_12 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3468085202963305973650899724264881298776989317020941046641280361629504768488770524303375204627254062453585549733847452520324561544857271234972356720793293561236080600791886569197910833576339157383758047884947074437138274383162170834448779616145670 (-4100279138139902691569301/1026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_13 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3468022195436301724341351802372455546121992183604106126993710788007677508620902150873178347907860580094492651241866941804634428881328352615845330296124109782443226195676344602295064813031065946712338540519740706806898540163201733170523901338276102 (-4100204688919007730945243/1026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_14 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3463225835351481644951745305901539017011349368254889746749762174754660737415348805561898079742052420081338914593831372847220938365801496322488411779846551878348792661883768140483990596914274477623754973817569521305684476203979980433533539183448321 (-1023633478497666388043283/256625000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_15 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3467273945238593295536862435893689875104666581325683783359515921781145492842726385488259287470812583133043640889795834033313538558783494440414847151017798306146586591496703267152015205358823047919408254671712372259021726580838003275103227421348097 (-2049659990121221422047183/513250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_16 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3462854874954790011827562489353089772212741065882830983575747782385047953809642796346726093709838104541564796841788923624266890928226730016295619339450003810933119440030511078522349850424903769137920448857485401488472833062091121599111709840068865 (-2047047679598891561622183/513250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_17 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3467498000942310601003632797791664007405929104252866765426265047490872551631511347683965267034834080151837207983888826954877947871082605215455903123284755194474501060769329256610336071233885979369115289226684632432273022137097249054242990722891904 (-81991697192484228177/20530000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_18 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3466236235492476009276898838056352304024280318051066177090633115922220169343716062788259493159521062297591199398579370186369931403645083406698433705129078504308940694048798947639469627824568263872804113292613988568824892030307568616406682614923392 (-2049046539374537818352817/513250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_19 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3464664719934689575858956243510879165412037663048584192916073149916432458171869350348667315338866886245258264144023483400042190997564791155418215812719613834294871050376073295216125732657692005128418999173288582097615777762578040927310609805258880 (-4096235091061424882383749/1026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_20 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3467575516610092849267416005802797025128465084943662348503926849806237359679207724553227196443153010067627139115579158596810440116147423242470068277584531021615427869699092544689277360649232991677180761585878750955208744588209196530194429223325953 (-4099676442076789455827139/1026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_21 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3467302440581521402501146955775935643363832471123157780327638362909763878216879656603981065928217603777736903864731035665729907047383316257587704583638227289565310901476907232284479745106015662929843414045496477203578542899135454965470619832897801 (-128104799332684190285907/32078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_22 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3466110845564820135397918865438609264765303564471015575964793745201030257482600762644585576896907875567937583637924475682606385972734260909726612076466374896074348332969920999708995778417709804172873667191630616270111624814884822051041141219873034 (-2048972396637406051108749/513250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_23 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3467550381321312726161286796835487621940939259783747431869957913292715457457396611171946745808127964402895497637774875080845451756445413383783229494380785857587761381744564922833791240532325387100908011482028721673717295396281068869102295877140610 (-4099646716523205352609641/1026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_24 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3466260537279452695050885006086560055101017386986353685170455709421918340175049538167434945137049245226568025245493852192784332566978238505118950170840919281895286484806206898316059284993153821692786687616974498735345124882882802500245651215765634 (-4098121727106594964483749/1026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_25 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3463807827986201647456709015924952991013822119471131997811040129450535296527440661035251203290721716180390792994835282381761276923737579911071742657751688090101219212794384879027414871270411093596037513779702507627427631989116009737071913424740482 (-4095221959226291329009641/1026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560301_26 : ReplayLeaf 185 15 := (decodeReplayLeaf 16 3463574838185022062524069840785221519743301227261908072590041763906979204878420427859305726416197696979499654001825328956731725872379648766475139958619468892179096948126866877953003651372991219817904020661983488806898828520660120712572433285963906 (-4094946530168113725503031/1026500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560301 : ChartTree 185 15 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560301_0)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560301_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560301_2)))
                (.split 2 false
                  (.split 1 true
                    (.leaf leaf_relativeHlawka320Band0BoxCap560301_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560301_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560301_5)))
                  (.split 1 true
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560301_6)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560301_7))
                    (.split 0 true
                      (.split 1 false
                        (.leaf leaf_relativeHlawka320Band0BoxCap560301_8)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560301_9)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560301_10)))
                      (.split 1 false
                        (.leaf leaf_relativeHlawka320Band0BoxCap560301_11)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560301_12)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560301_13)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560301_14))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560301_15)
              (.leaf leaf_relativeHlawka320Band0BoxCap560301_16)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560301_17)
              (.leaf leaf_relativeHlawka320Band0BoxCap560301_18))
            (.leaf leaf_relativeHlawka320Band0BoxCap560301_19)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560301_20)
          (.leaf leaf_relativeHlawka320Band0BoxCap560301_21)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560301_22))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560301_23)
          (.leaf leaf_relativeHlawka320Band0BoxCap560301_24))
        (.leaf leaf_relativeHlawka320Band0BoxCap560301_25))
      (.leaf leaf_relativeHlawka320Band0BoxCap560301_26))

private def supportIndex_relativeHlawka320Band0BoxCap560301 {n : ℕ} (start : ℕ) (h : start+n≤185)
    (j : Fin n) : Fin 185 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560301_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560301.support (supportIndex_relativeHlawka320Band0BoxCap560301 0 (by decide) j)).witness).Valid supportGridRelative1027d320n128 (1027/707:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560301_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560301.support (supportIndex_relativeHlawka320Band0BoxCap560301 64 (by decide) j)).witness).Valid supportGridRelative1027d320n128 (1027/707:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560301_through185 : ∀ j : Fin 57, ((model_relativeHlawka320Band0BoxCap560301.support (supportIndex_relativeHlawka320Band0BoxCap560301 128 (by decide) j)).witness).Valid supportGridRelative1027d320n128 (1027/707:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560301 : ∀ j, ((model_relativeHlawka320Band0BoxCap560301.support j).witness).Valid supportGridRelative1027d320n128 (1027/707:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560301 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560301_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560301 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560301_through128 a
    rwa [hEq] at hValid
  by_cases ht185 : j.val<185
  · let a : Fin 57 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560301 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560301_through185 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560301_0_valid : leaf_relativeHlawka320Band0BoxCap560301_0.Valid model_relativeHlawka320Band0BoxCap560301 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560301_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_1_valid : leaf_relativeHlawka320Band0BoxCap560301_1.Valid model_relativeHlawka320Band0BoxCap560301 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560301_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_2_valid : leaf_relativeHlawka320Band0BoxCap560301_2.Valid model_relativeHlawka320Band0BoxCap560301 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560301_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_3_valid : leaf_relativeHlawka320Band0BoxCap560301_3.Valid model_relativeHlawka320Band0BoxCap560301 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560301_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_4_valid : leaf_relativeHlawka320Band0BoxCap560301_4.Valid model_relativeHlawka320Band0BoxCap560301 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560301_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_5_valid : leaf_relativeHlawka320Band0BoxCap560301_5.Valid model_relativeHlawka320Band0BoxCap560301 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560301_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_6_valid : leaf_relativeHlawka320Band0BoxCap560301_6.Valid model_relativeHlawka320Band0BoxCap560301 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560301_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_7_valid : leaf_relativeHlawka320Band0BoxCap560301_7.Valid model_relativeHlawka320Band0BoxCap560301 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560301_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_8_valid : leaf_relativeHlawka320Band0BoxCap560301_8.Valid model_relativeHlawka320Band0BoxCap560301 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560301_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_9_valid : leaf_relativeHlawka320Band0BoxCap560301_9.Valid model_relativeHlawka320Band0BoxCap560301 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560301_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_10_valid : leaf_relativeHlawka320Band0BoxCap560301_10.Valid model_relativeHlawka320Band0BoxCap560301 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560301_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_11_valid : leaf_relativeHlawka320Band0BoxCap560301_11.Valid model_relativeHlawka320Band0BoxCap560301 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560301_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_12_valid : leaf_relativeHlawka320Band0BoxCap560301_12.Valid model_relativeHlawka320Band0BoxCap560301 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560301_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_13_valid : leaf_relativeHlawka320Band0BoxCap560301_13.Valid model_relativeHlawka320Band0BoxCap560301 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560301_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_14_valid : leaf_relativeHlawka320Band0BoxCap560301_14.Valid model_relativeHlawka320Band0BoxCap560301 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560301_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_15_valid : leaf_relativeHlawka320Band0BoxCap560301_15.Valid model_relativeHlawka320Band0BoxCap560301 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560301_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_16_valid : leaf_relativeHlawka320Band0BoxCap560301_16.Valid model_relativeHlawka320Band0BoxCap560301 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560301_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_17_valid : leaf_relativeHlawka320Band0BoxCap560301_17.Valid model_relativeHlawka320Band0BoxCap560301 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560301_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_18_valid : leaf_relativeHlawka320Band0BoxCap560301_18.Valid model_relativeHlawka320Band0BoxCap560301 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560301_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_19_valid : leaf_relativeHlawka320Band0BoxCap560301_19.Valid model_relativeHlawka320Band0BoxCap560301 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560301_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_20_valid : leaf_relativeHlawka320Band0BoxCap560301_20.Valid model_relativeHlawka320Band0BoxCap560301 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560301_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_21_valid : leaf_relativeHlawka320Band0BoxCap560301_21.Valid model_relativeHlawka320Band0BoxCap560301 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560301_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_22_valid : leaf_relativeHlawka320Band0BoxCap560301_22.Valid model_relativeHlawka320Band0BoxCap560301 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560301_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_23_valid : leaf_relativeHlawka320Band0BoxCap560301_23.Valid model_relativeHlawka320Band0BoxCap560301 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560301_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_24_valid : leaf_relativeHlawka320Band0BoxCap560301_24.Valid model_relativeHlawka320Band0BoxCap560301 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560301_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_25_valid : leaf_relativeHlawka320Band0BoxCap560301_25.Valid model_relativeHlawka320Band0BoxCap560301 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560301_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560301_26_valid : leaf_relativeHlawka320Band0BoxCap560301_26.Valid model_relativeHlawka320Band0BoxCap560301 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560301) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560301_26 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560301 : tree_relativeHlawka320Band0BoxCap560301.Valid model_relativeHlawka320Band0BoxCap560301 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560301_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560301_1_valid,leaf_relativeHlawka320Band0BoxCap560301_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560301_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560301_4_valid,leaf_relativeHlawka320Band0BoxCap560301_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560301_6_valid,leaf_relativeHlawka320Band0BoxCap560301_7_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560301_8_valid,⟨leaf_relativeHlawka320Band0BoxCap560301_9_valid,leaf_relativeHlawka320Band0BoxCap560301_10_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560301_11_valid,⟨leaf_relativeHlawka320Band0BoxCap560301_12_valid,leaf_relativeHlawka320Band0BoxCap560301_13_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560301_14_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560301_15_valid,leaf_relativeHlawka320Band0BoxCap560301_16_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560301_17_valid,leaf_relativeHlawka320Band0BoxCap560301_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560301_19_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560301_20_valid,leaf_relativeHlawka320Band0BoxCap560301_21_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560301_22_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560301_23_valid,leaf_relativeHlawka320Band0BoxCap560301_24_valid⟩,leaf_relativeHlawka320Band0BoxCap560301_25_valid⟩,leaf_relativeHlawka320Band0BoxCap560301_26_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560301 (p : ℝ) (hpa : (2053/640 : ℝ)≤p) (hpb : p≤(1027/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119665253/102650000 : ℝ) (295589667/128312500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560301.orders model_relativeHlawka320Band0BoxCap560301.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560301,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560301.orders model_relativeHlawka320Band0BoxCap560301.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560301.orders model_relativeHlawka320Band0BoxCap560301.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560301.caps j).Valid (2053/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560300_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560301_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560301_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560301_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560300_6_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560301.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560301.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560301,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560301.signs i (model_relativeHlawka320Band0BoxCap560301.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560301 p (2053/640 : ℝ) (1027/320:ℚ) (1027/707:ℚ) supportGridRelative1027d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1027d320n128,support_relativeHlawka320Band0BoxCap560301,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560301 valid_relativeHlawka320Band0BoxCap560301
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (2053/640 : ℝ)≤p) (hb : p≤(1027/320 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (119665253/102650000 : ℝ) (295589667/128312500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560300 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560301 p ha hb X h he ht

#print axioms solution
