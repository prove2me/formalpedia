-- Prove2me | solution 1 for Hlawka320.b1r56p31
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:01:26.114109+00:00
-- url     : https://prove2.me/submissions/4396d0ec-6feb-4cad-aa0d-dafb8ae7e735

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

def gridExponentsRelative131d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112658485604, 10112658485607), (10225701506607, 10225701506610), (10339127402409, 10339127402412),
  (10452934532226, 10452934532229), (10567121274702, 10567121274705), (10681686027537, 10681686027540), (10796627207121, 10796627207124),
  (10911943248178, 10911943248181), (11027632603423, 11027632603426), (11143693743223, 11143693743226), (11260125155267, 11260125155270),
  (11376925344253, 11376925344256), (11494092831569, 11494092831572), (11611626154994, 11611626154997), (11729523868401, 11729523868404),
  (11847784541467, 11847784541470), (11966406759393, 11966406759396), (12085389122630, 12085389122633), (12204730246610, 12204730246613),
  (12324428761483, 12324428761486), (12444483311866, 12444483311869), (12564892556591, 12564892556594), (12685655168463, 12685655168466),
  (12806769834023, 12806769834026), (12928235253315, 12928235253318), (13050050139661, 13050050139664), (13172213219439, 13172213219442),
  (13294723231870, 13294723231873), (13417578928800, 13417578928803), (13540779074502, 13540779074505), (13664322445469, 13664322445472),
  (13788207830218, 13788207830221), (13912434029098, 13912434029101), (14036999854103, 14036999854106), (14161904128685, 14161904128688),
  (14287145687573, 14287145687576), (14412723376601, 14412723376604), (14538636052532, 14538636052535), (14664882582891, 14664882582894),
  (14791461845797, 14791461845800), (14918372729805, 14918372729808), (15045614133744, 15045614133747), (15173184966568, 15173184966571),
  (15301084147195, 15301084147198), (15429310604367, 15429310604370), (15557863276501, 15557863276504), (15686741111545, 15686741111548),
  (15815943066841, 15815943066844), (15945468108986, 15945468108989), (16075315213700, 16075315213703), (16205483365694, 16205483365697),
  (16335971558540, 16335971558543), (16466778794546, 16466778794549), (16597904084630, 16597904084633), (16729346448205, 16729346448208),
  (16861104913051, 16861104913054), (16993178515206, 16993178515209), (17125566298847, 17125566298850), (17258267316181, 17258267316184),
  (17391280627332, 17391280627335), (17524605300235, 17524605300238), (17658240410529, 17658240410532), (17792185041455, 17792185041458),
  (17926438283750, 17926438283753), (18060999235552, 18060999235555), (18195867002297, 18195867002300), (18331040696627, 18331040696630),
  (18466519438290, 18466519438293), (18602302354053, 18602302354056), (18738388577606, 18738388577609), (18874777249474, 18874777249477),
  (19011467516930, 19011467516933), (19148458533907, 19148458533910), (19285749460913, 19285749460916), (19423339464950, 19423339464953),
  (19561227719428, 19561227719431), (19699413404088, 19699413404091), (19837895704921, 19837895704924), (19976673814092, 19976673814095),
  (20115746929860, 20115746929863), (20255114256507, 20255114256510), (20394775004261, 20394775004264), (20534728389226, 20534728389229),
  (20674973633309, 20674973633312), (20815509964150, 20815509964153), (20956336615054, 20956336615057), (21097452824920, 21097452824923),
  (21238857838180, 21238857838183), (21380550904727, 21380550904730), (21522531279856, 21522531279859), (21664798224196, 21664798224199),
  (21807351003652, 21807351003655), (21950188889338, 21950188889341), (22093311157522, 22093311157525), (22236717089564, 22236717089567),
  (22380405971857, 22380405971860), (22524377095771, 22524377095774), (22668629757593, 22668629757596), (22813163258477, 22813163258480),
  (22957976904383, 22957976904386), (23103070006028, 23103070006031), (23248441878828, 23248441878831), (23394091842850, 23394091842853),
  (23540019222758, 23540019222761), (23686223347761, 23686223347764), (23832703551568, 23832703551571), (23979459172332, 23979459172335),
  (24126489552607, 24126489552610), (24273794039298, 24273794039301), (24421371983613, 24421371983616), (24569222741019, 24569222741022),
  (24717345671194, 24717345671197), (24865740137984, 24865740137987), (25014405509358, 25014405509361), (25163341157362, 25163341157365),
  (25312546458081, 25312546458084), (25462020791593, 25462020791596), (25611763541925, 25611763541928), (25761774097020, 25761774097023),
  (25912051848687, 25912051848690), (26062596192566, 26062596192569), (26213406528089, 26213406528092), (26364482258440, 26364482258443),
  (26515822790515, 26515822790518), (26667427534888, 26667427534891), (26819295905769, 26819295905772), (26971427320972, 26971427320975),
  (27123821201876, 27123821201879)
]

def supportGridRelative131d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative131d40n128[i.val]!⟩

theorem supportGridValidRelative131d40n128 : supportGridRelative131d40n128.Valid (131/91:ℚ) (131/91:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (261/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (94686116337/400000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (163658786211/1000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (494686116337/400000000000 : ℝ) ^ (261/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(494686116337/400000000000:ℚ)) (y:=(2:ℚ)) (p:=(261/80:ℚ)) ⟨494686116337, 400000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2800748154107/2000000000000 : ℝ) ^ (261/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2800748154107/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(261/80:ℚ)) ⟨2800748154107, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (261/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(402229907/339300000:ℚ),(127573073/56550000:ℚ),(71317/100000:ℚ),(94686116337/400000000000:ℚ),(163658786211/1000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560310_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000993/2500000000000:ℚ),(69339/25000000:ℚ),(69339/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560310_0_valid : cap_relativeHlawka320Band1BoxCap560310_0.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560310_0) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560310_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973774979041/10000000000000:ℚ),(277139/100000000:ℚ),(1187679/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560310_1_valid : cap_relativeHlawka320Band1BoxCap560310_1.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560310_1) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560310_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973774979041/10000000000000:ℚ),(1187679/50000000:ℚ),(277139/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560310_2_valid : cap_relativeHlawka320Band1BoxCap560310_2.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560310_2) (p:=(261/80:ℚ)) (caps:=![⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560310_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000993/2500000000000:ℚ),(1326357/100000000:ℚ),(69339/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560310_3_valid : cap_relativeHlawka320Band1BoxCap560310_3.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560310_3) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560310_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000993/2500000000000:ℚ),(69339/25000000:ℚ),(1326357/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560310_4_valid : cap_relativeHlawka320Band1BoxCap560310_4.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560310_4) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560310_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9947593516541/10000000000000:ℚ),(2373507/100000000:ℚ),(2373507/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560310_5_valid : cap_relativeHlawka320Band1BoxCap560310_5.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560310_5) (p:=(261/80:ℚ)) (caps:=![⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560310_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493443744743/2500000000000:ℚ),(1187679/50000000:ℚ),(1325323/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560310_6_valid : cap_relativeHlawka320Band1BoxCap560310_6.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560310_6) (p:=(261/80:ℚ)) (caps:=![⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560310_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493443744743/2500000000000:ℚ),(1325323/100000000:ℚ),(1187679/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560310_7_valid : cap_relativeHlawka320Band1BoxCap560310_7.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560310_7) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560310_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000001107/10000000000000:ℚ),(1326357/100000000:ℚ),(1326357/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560310_8_valid : cap_relativeHlawka320Band1BoxCap560310_8.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560310_8) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560310 : ChartReplay 128 104 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative131d40n128 (by decide) (131/91:ℚ) 7226351184768872706085615586635734727739272451525359221603379901972782228986148033401814261187523325052986321596393640933030052424303951461258246340296633919020241170140359973033093903053283343401970543072333974663703679106187670960645776555010258095726241878913667756582056206862386459614771228318827478820844687458210331348427353037226938400819683386122948837257472363140330379226675803607595768427919948890556185056545174259160385671379895071794066674328833302308249410664699565041003303885067057287662504430401490745420956072799625371154208642276703803223426357818531944302344936830584534468678235770425762281631225927622003557778226482000861528197185311436717260987452490494889813442010025630025999635315261734950890810303561032933471550498351857653899200991106363913140821280487596944377254378153484958021827358824474399747667185203827118671063138850286743278250698877936556126928739873628788010005527599351829174404907133725424844632761018607023818690989124996571971315726957148600681066920889906613647063919561703517919773993087769011132627043800009679122238414182327278269709370189899173934973532734478638119025043947300870455992945584679902741076006797783511557561524729985796234960354707712625288880495090344687884851957558864168582497838085602151552026104716383428784420712472405811258654082627401529380411817803716665461837503930711484554191530210032996035007329067906087867896405842453538223339259407300918759477823330207405787880126822915552986014097407161775470508555160666927402178431015656038590513189882430711269961454346692016468222337448399983918771201882741341104455554308691744440940994279272661122641046178975383387091422743601171667946702320473897392960150602455445888001322782046632619641598165115942587545502155867209076879493118065032419063462838292041968732235480810814575785460305011544449234319576361654149790149590241589490922688641046294895149111605309941066505833694766369784619712200856087516075772890953131556385326443477069321574318507888471748191831488060651057901460838409170657476313823413408486942955957423198908438859908596763868242513704297137388888073168611218879872625547049949771897980851676476461283670401778317094898354064003072962166917536186665840350025866351591244478649648198958830482822987213434216240719738699084240984717307755739415597266495225276567564458767928170774825503845988983101812411373193766607411228927498627290711217156981938959687782341741028969302126174098517277734979404891739603445411053678749402255694744601381893108251112449561246321141100423423715067166553400975585633370594205307474406527955808078535868571023195786567800349859195776203473118223484714293013346552099396040944814686804706612561726079486475652826703220 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560310_0,cap_relativeHlawka320Band1BoxCap560310_1,cap_relativeHlawka320Band1BoxCap560310_2,cap_relativeHlawka320Band1BoxCap560310_3,cap_relativeHlawka320Band1BoxCap560310_4,cap_relativeHlawka320Band1BoxCap560310_5,cap_relativeHlawka320Band1BoxCap560310_6,cap_relativeHlawka320Band1BoxCap560310_7,cap_relativeHlawka320Band1BoxCap560310_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560310_0 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3570500460843682248637977260997931815229962229774863482790721178052740677207410819038580003921262670282220101159753627427918337648685885157544927645033528765706673892279361291944957854768729670533158778941758564237993448899685309936583712757141760 (-193796154070402251512731/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_1 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3570434692341951977539317712511393167758311995665124821357679740265958068234461763060101190049487861768546737528881198697175339804800685103923305962060221909667669195606328572039842973411363743244775300290730567228873021104182648520468467921604864 (-7751703438147737161/1885000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_2 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3569661827794090718589592967797977119139417174505956287036805856618044901792655028127701515508386524154129579515394979761033905423042939386738584777204175214345199052375300755963956318719692468842697230123056181683055106763973678814050220567408768 (-775002560355490295625259/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_3 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3569661384996257284935279280298299439095643857480427064182516668403232844303757743832438382293211539413051852123925118845911201786275173635479605095995940764651154636494698221367848273206111435066141279147528209461719096034959106890407603961569408 (-775002463867364093675049/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_4 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3570558154796685374346255613347835659737360717980375805338780788808815861819730774061423307026289486933310418341502173933559781928514218811032219429369032525678008042116902071988157462532856666676668819228806473882693584171385322403229489837527299 (-775197151490519965474951/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_5 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3570439172414149152288155232885676096707380983810239674630969625557187479521300458895390198717789531354728908763723698834591312816745912076697941299418239984049263291676074047848505365603816654283319804649283630791487072569225556598539663003767040 (-193792828668536755687577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_6 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3569662765483620402303188223096921514118085459982037586702221016835945884488478312326445132043963226815686681030858485883505783686160494514145161269242922238260668095758350075021705512873539260885154240820333439642022430744461083928730403554922624 (-387501374960603940900049/94250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_7 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3570661196457218784584946952050689147827949466656753727795839154169877803111656953196551928191968091216922899726765595300893132546811788414508278503452960578482605954243701009911128935034272848472402401776378613850869804225852736359245171476549888 (-96902439360476721937577/23562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_8 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3570167919670773597484175936918851805681051309388566575085003078689904616418467533588786064904645278303181238253386983233132572135127573771634369537015763372964303214699339993082556650131268951264904618526032030531649694000235677191267387213181056 (-775112430404420255925357/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_9 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3568520946152783888983440273820906760646843184643696031620677301214760771155283718692095320244501356558212802838904176170219101225769124583109854298727587900361660855631175185301703795289780620078709360925758644333054344948849990530936559794016515 (-774754857112943109375357/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_10 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3569904402866018539547108458328081650924307525420405866875278045361189575677408599476421327212133916657063688515558446226637980920040116431398519960030640141250009390579106068659081190019592455066148732310103391081852458622510590332267090384408835 (-775055211399293143262549/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_11 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3569196681693535128224098039691956932485297426236631154760631733320551923006395002040298126573812111773717969756522187163346359241136787084815509714726950739688635179766313585803127701825921251560308891379422542277346481098041608099646947002044672 (-774901550764107196025357/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_12 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3568940770592741782736095821073990872629027813196519082257021953970889051319422829904415204630862885818031275080592307878100219337397700142492654241428916141788986627986804698528069297227350493774674961415353136736128102375554199924345522161340672 (-774846002675061653162549/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_13 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3570392939110952426736059663702742163612178630083731632427455017258447002159703603907080187302571620050829839858916590799466113960311592831449751913417654389576284940664932006008309654027960695188917821020312827477138210178991120801048136140714112 (-193790318560703231081327/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_14 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3570756476132200831661767516632160709637648341970063434261137644258445506086973849171249233869662698282321837510729197088034260944797707076531572125798546010944768294752698701274707732537684348878800624446837618627911373903940804889684682215674115 (-775240203163338706200259/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_15 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3570282291746456659008741146028362752347605447302639896249953992266906643236497796207922289582692123734448389601551513585932545100343290945293308557038499532544039324739080156580957986512750926060610682213328064403415962026042037951057240355131648 (-193784311484183447893673/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_16 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3569885518840769044448594055940737769533033258916835721943149348152174697003829201761874870762742132496775704846340268065586790596147959155597079483907239782218380036991107652998106931087887505412901130577971005373535808354153753543929004095553664 (-193762779167680279693827/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560310_17 : ReplayLeaf 104 9 := (decodeReplayLeaf 16 3569719157090054784981615520437976358053437795280951033806598782647318142285836418420970753047353540243829299424333900995364906329276727600700959995880918653872957607620992805630119944555001850631054672070523963248550492137808297450554865027551362 (-775015001300430435639323/188500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560310 : ChartTree 104 9 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560310_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560310_1))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560310_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560310_3)))
          (.leaf leaf_relativeHlawka320Band1BoxCap560310_4))
        (.split 1 true
          (.split 2 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560310_5)
              (.leaf leaf_relativeHlawka320Band1BoxCap560310_6))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560310_7)
              (.leaf leaf_relativeHlawka320Band1BoxCap560310_8)))
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560310_9)
            (.leaf leaf_relativeHlawka320Band1BoxCap560310_10))))
      (.split 2 true
        (.split 0 false
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560310_11)
            (.leaf leaf_relativeHlawka320Band1BoxCap560310_12))
          (.leaf leaf_relativeHlawka320Band1BoxCap560310_13))
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560310_14)
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560310_15)
            (.leaf leaf_relativeHlawka320Band1BoxCap560310_16)))))
    (.leaf leaf_relativeHlawka320Band1BoxCap560310_17)

private def supportIndex_relativeHlawka320Band1BoxCap560310 {n : ℕ} (start : ℕ) (h : start+n≤104)
    (j : Fin n) : Fin 104 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560310_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560310.support (supportIndex_relativeHlawka320Band1BoxCap560310 0 (by decide) j)).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560310_through104 : ∀ j : Fin 40, ((model_relativeHlawka320Band1BoxCap560310.support (supportIndex_relativeHlawka320Band1BoxCap560310 64 (by decide) j)).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560310 : ∀ j, ((model_relativeHlawka320Band1BoxCap560310.support j).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560310 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560310_through64 a
    rwa [hEq] at hValid
  by_cases ht104 : j.val<104
  · let a : Fin 40 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560310 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560310_through104 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560310_0_valid : leaf_relativeHlawka320Band1BoxCap560310_0.Valid model_relativeHlawka320Band1BoxCap560310 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560310_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_1_valid : leaf_relativeHlawka320Band1BoxCap560310_1.Valid model_relativeHlawka320Band1BoxCap560310 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560310_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_2_valid : leaf_relativeHlawka320Band1BoxCap560310_2.Valid model_relativeHlawka320Band1BoxCap560310 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560310_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_3_valid : leaf_relativeHlawka320Band1BoxCap560310_3.Valid model_relativeHlawka320Band1BoxCap560310 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560310_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_4_valid : leaf_relativeHlawka320Band1BoxCap560310_4.Valid model_relativeHlawka320Band1BoxCap560310 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560310_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_5_valid : leaf_relativeHlawka320Band1BoxCap560310_5.Valid model_relativeHlawka320Band1BoxCap560310 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560310_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_6_valid : leaf_relativeHlawka320Band1BoxCap560310_6.Valid model_relativeHlawka320Band1BoxCap560310 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560310_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_7_valid : leaf_relativeHlawka320Band1BoxCap560310_7.Valid model_relativeHlawka320Band1BoxCap560310 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560310_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_8_valid : leaf_relativeHlawka320Band1BoxCap560310_8.Valid model_relativeHlawka320Band1BoxCap560310 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560310_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_9_valid : leaf_relativeHlawka320Band1BoxCap560310_9.Valid model_relativeHlawka320Band1BoxCap560310 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560310_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_10_valid : leaf_relativeHlawka320Band1BoxCap560310_10.Valid model_relativeHlawka320Band1BoxCap560310 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560310_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_11_valid : leaf_relativeHlawka320Band1BoxCap560310_11.Valid model_relativeHlawka320Band1BoxCap560310 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560310_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_12_valid : leaf_relativeHlawka320Band1BoxCap560310_12.Valid model_relativeHlawka320Band1BoxCap560310 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560310_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_13_valid : leaf_relativeHlawka320Band1BoxCap560310_13.Valid model_relativeHlawka320Band1BoxCap560310 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560310_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_14_valid : leaf_relativeHlawka320Band1BoxCap560310_14.Valid model_relativeHlawka320Band1BoxCap560310 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560310_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_15_valid : leaf_relativeHlawka320Band1BoxCap560310_15.Valid model_relativeHlawka320Band1BoxCap560310 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560310_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_16_valid : leaf_relativeHlawka320Band1BoxCap560310_16.Valid model_relativeHlawka320Band1BoxCap560310 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560310_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560310_17_valid : leaf_relativeHlawka320Band1BoxCap560310_17.Valid model_relativeHlawka320Band1BoxCap560310 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560310) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560310_17 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560310 : tree_relativeHlawka320Band1BoxCap560310.Valid model_relativeHlawka320Band1BoxCap560310 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560310_0_valid,leaf_relativeHlawka320Band1BoxCap560310_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560310_2_valid,leaf_relativeHlawka320Band1BoxCap560310_3_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560310_4_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560310_5_valid,leaf_relativeHlawka320Band1BoxCap560310_6_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560310_7_valid,leaf_relativeHlawka320Band1BoxCap560310_8_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560310_9_valid,leaf_relativeHlawka320Band1BoxCap560310_10_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560310_11_valid,leaf_relativeHlawka320Band1BoxCap560310_12_valid⟩,leaf_relativeHlawka320Band1BoxCap560310_13_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560310_14_valid,⟨leaf_relativeHlawka320Band1BoxCap560310_15_valid,leaf_relativeHlawka320Band1BoxCap560310_16_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560310_17_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560310 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560310.orders model_relativeHlawka320Band1BoxCap560310.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560310,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560310.orders model_relativeHlawka320Band1BoxCap560310.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560310.orders model_relativeHlawka320Band1BoxCap560310.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560310.caps j).Valid (261/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560310_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560310_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560310_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560310_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560310_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560310_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560310_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560310_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560310_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560310.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560310.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560310,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560310.signs i (model_relativeHlawka320Band1BoxCap560310.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560310 p (261/80 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridRelative131d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative131d40n128,support_relativeHlawka320Band1BoxCap560310,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560310 valid_relativeHlawka320Band1BoxCap560310
private def model_relativeHlawka320Band1BoxCap560311 : ChartReplay 128 121 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative131d40n128 (by decide) (131/91:ℚ) 1926149161768594038644325693640185757900923637354617885185056758535367515752714625924319928116694262984526149999494389693520522659688894283273497902175912827307480922120654192745355184355334056436279095450469532124074099328737585806940339247672346503938207266817487854034942367097550460288610631788512380900538309060778930881715385737914335857681194907573365564093918868712207628921860301221855450594860677434051764750226886943404038462795562677847329803370351872571452447392447374581098090115944333484489527652116056463273006330803531815150823329434172826434292222946486813347427384561168540522470093023558305854613342218189494512234867912675367085303691992515827280214124850781570231181650211519311861994076939864816346599886796487462553457717340988561602210733245038891795491594406545728673867603410156610335644305692232827861799132339073526662119180949886006250412249987091883070791023430418419662361926003052369246549078425282702384563382066971646083301608439234515844190163154584185950006988701341983278517556276076393862601875481420651161795425307915035568346574592724561888328074579275296058730923503311740526250257650455178620620800366792100367329919612278160739876788076624008748971784195611643072315569644644466850589195113688953494326985669574547486542862230007947352020497526561066670681692719226061202041104113008168711960500256258358065673621443449412368032019284303848424267801368357495824945000334347177979877725224587967423108082525810898756035496268645391622377847024759101468801780041360245096343521652583460220764694128257321996729291063566482619586188783134775371816703941239400819398732240548090719023049427020234126227500339047566543106111383136486956029860658409739239702021356882693144642190923443466503929465090766690445086130548989815504857422570733280899196084921053305788553751065213306309461785520773544774302831310798287025085577083667860309518491826201978933398007438565561534521980796045704284157581118282940924074614485538064542239421948221609005308420407060109514352323105378704938430485454129411300446844590547976197505705341521394129613734439587632542347975988682510591782636293837889272595432550400912798749267999814376969218324399440507628935319069838048552982509327298330548151109074687398128024584921576481117346406935244064513722967074817281186954911195657413812652682297804049685567572936607063610553772404372783357678508476466642109535606971185316848343280699809345905326608883288136671296852538747261342632927436627402499685445280382388316556928741465532725205012305878820407019396332566788227693495638286708963771301747681140824650147739679468613490439236277534013308173491652120358482171955730251870759012951078037655710421413646763779874883353910390144121684123833240118993909065624458074592020430489715271651003270330044788761667208062275036510187947331692401800281180008297705200300275800212562762834843491495547898427528414698666549658366435550451954188728496195442123640896093573404024879328609258042998248817386371853170319539450905334559451311340523632033654332217106756629925953399402059384137571281009280627238918820704054638170450694108648292799344152608499513170734628897628 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560310_0,cap_relativeHlawka320Band1BoxCap560310_1,cap_relativeHlawka320Band1BoxCap560310_2,cap_relativeHlawka320Band1BoxCap560310_4,cap_relativeHlawka320Band1BoxCap560310_6,cap_relativeHlawka320Band1BoxCap560310_3,cap_relativeHlawka320Band1BoxCap560310_5,cap_relativeHlawka320Band1BoxCap560310_8,cap_relativeHlawka320Band1BoxCap560310_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560311_0 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3569997364364107933862493449177781983890673716301198913432190097505133979167825034337285161829195151489267740187478065252589377427946842180446627249695555282572715220308120062859481273590542167770188885720469883350001534245194354178784248304128256 (-15501507867632667131/3770000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_1 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3569899219526673910453735410783587902923754260032977448268160380019480539417598334086850279974230112964233242081553894204863732857599254866152234700687606949762406615592708507367572011338821390751061479820240782100075210016037784192930193603395713 (-193763522280972729387577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_2 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3569587281476485765217832559899937077597581450974304787006257058018473481593360473552912075416419230797370161971020402238602896425650761714511589955625630249879272291907622823152919480146807491323865558915661893913346686061721570737242048995414272 (-774986354233171686075049/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_3 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3569542454707583179543127999769859191896817654567509033932714831828590231877124474863439732924642844210885718801393306941263530248674965498430139628140187112027447248601518312784611820707280974690575748367253868356450338159685148032320426752716929 (-193744154929670701925077/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_4 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3569314596151884882947112576233200857886945705509247292813465968727630062436983740809059055019393539042989159565318123109202380327778462473907885151871884167009247900271869437545358179768303872411763356537618934519037830547559027243974234608914561 (-154985433276707620045133/37700000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_5 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3568947933498871033508944100998924629067289031388703497004746849668749421024801643954257045122941828184621203523841434857205264375364882760601816523377049654870807241570036022484465283772350782936980171558396638089272971582138612285348964811878529 (-387423777309517371325049/94250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_6 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3569199807325300139480399374929335885475855581862803080846275198517055960944894864878445463560844866693220718035151817024230774887571863200241540358782964284966510883070119272851543602962567144768986301060632958286733846457427559476062610549469315 (-15498044820377500697/3770000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_7 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3569199364527466706234834461865999003566595051305461443209419024246671255531627566251177545877812192095332123834632410888665476204868208756486218017648815582674271840549457283041012406769945325629399799276492164345278778417966266627838086501380225 (-774902138124318125625049/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_8 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3568826268282402416305379834680734069313109389967953725600615980363387735822513919450457534110524803458518345758531250583964995017586520230280153494217621131551948368834156677142435519670973262893834932024692864784572217620068046783927607352983681 (-774821149835735769499741/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_9 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3568825851531500361314395167400598193030221005078073080386997492076733656294769133858004476246606729212338806320771662689918543671891629880431660434730327732264417780656492232793893342536513662661152643576761010797715441270753616486121199336800385 (-774821058075447708700357/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_10 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3569902735862410091223348489344437169231641879347093221141817778905340477615458217637602431973680264461274999162258251506319905206831718057237309585237337169247893776844693790334688321431687989969896358877536619943705071207072175414576222294057088 (-775054843361650877725357/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_11 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3569628253299543807427075187297751476986003705603536110528256372054097391284443381565098012016199567844467845750525210755194843656329009025314467235156773549466096043285759575105093543477860681308590792448133804083062810501395574488299528798753026 (-774995263414271837074951/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_12 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3569075355087174188112382876312526759888344569292098076424326710441566285590819121759032846965690001580937400145265526027852078562740778784586842096428588509084003916999649237398978703846953457453510882780218658664017808750618877295297878670692483 (-774875214869986186825357/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_13 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3570025182486819697372239077682972924283327573982523342471622397101230908530663503424872907071539720479823417290256869074392548414961942474060842157403029553867217241172277272514683137267752070065697623333861728940562408177305138481496500025315590 (-1550162895338876861/377000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_14 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3569874448894932923543651325687848050850810528556233659902991813819808743690091243885360358180871613144032674435116769856062164692378215108418816747341890714906369503772238009857961027551149039277876654447774981067953251563538638700490720094081286 (-193762178348978638124923/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_15 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3569793807595385682995712410256486087799635737443065954341929798634847626944543778075813881076142719068430872850702425862714507533372761726708062850407827171658340656003251712999741372573712962745068992829100878271980596923079601621565857922699526 (-387515599374306006318953/94250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_16 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3569228328715159877500606913579010950339103115190372246280471642324409360662546489122902960252491257999584960768249091928935501605629689255329585795733575864943383467568954675753952032161564290242602574822908954689971538780692567641450879771836547 (-774908431613599062225259/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_17 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3568947178137860542706929166314754084007647648747840691930012405631978991300180159882269876358735531833557941876516446600135432995150508189990326640124170656646828843466488336793707261880868360008356563959669663845230232476283752189355799488917635 (-15496947779230204187/3770000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_18 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3569939696458035931649080342297488804877091406031628818034658566505171128449187323640557952279696120535908438729395842504333748885063912216201605398604796011159893832256612039247242743408625198638359307523866510083239679665599406932352769177309446 (-48441430328286356282851/11781250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_19 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3569715380285005354746601715778807722327461187790962078757417442034160505420658811359290927242453362339862973939132650889386074053040542255307335714666454447687829615226702110488514812649907394278163792874734895035138236774315071221095250784309510 (-15500283511734265937/3770000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560311_20 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3569266565610422927676618529620829167101399366507739691778856504578032609441410169719254468567961922116715450654400346367307494845353059698999874913139309222406033833905129713981586239160896559644940559557720967516081713775891135368154199076524295 (-774916729055439026189323/188500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560311 : ChartTree 121 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560311_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560311_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560311_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560311_3)))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560311_4)
            (.leaf leaf_relativeHlawka320Band1BoxCap560311_5)))
        (.split 2 false
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560311_6)
            (.leaf leaf_relativeHlawka320Band1BoxCap560311_7))
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560311_8)
            (.leaf leaf_relativeHlawka320Band1BoxCap560311_9))))
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560311_10)
              (.leaf leaf_relativeHlawka320Band1BoxCap560311_11))
            (.leaf leaf_relativeHlawka320Band1BoxCap560311_12))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560311_13)
              (.leaf leaf_relativeHlawka320Band1BoxCap560311_14))
            (.leaf leaf_relativeHlawka320Band1BoxCap560311_15)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560311_16)
            (.leaf leaf_relativeHlawka320Band1BoxCap560311_17))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560311_18)
            (.leaf leaf_relativeHlawka320Band1BoxCap560311_19)))))
    (.leaf leaf_relativeHlawka320Band1BoxCap560311_20)

private def supportIndex_relativeHlawka320Band1BoxCap560311 {n : ℕ} (start : ℕ) (h : start+n≤121)
    (j : Fin n) : Fin 121 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560311_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560311.support (supportIndex_relativeHlawka320Band1BoxCap560311 0 (by decide) j)).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560311_through121 : ∀ j : Fin 57, ((model_relativeHlawka320Band1BoxCap560311.support (supportIndex_relativeHlawka320Band1BoxCap560311 64 (by decide) j)).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560311 : ∀ j, ((model_relativeHlawka320Band1BoxCap560311.support j).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560311 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560311_through64 a
    rwa [hEq] at hValid
  by_cases ht121 : j.val<121
  · let a : Fin 57 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560311 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560311_through121 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560311_0_valid : leaf_relativeHlawka320Band1BoxCap560311_0.Valid model_relativeHlawka320Band1BoxCap560311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560311_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_1_valid : leaf_relativeHlawka320Band1BoxCap560311_1.Valid model_relativeHlawka320Band1BoxCap560311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560311_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_2_valid : leaf_relativeHlawka320Band1BoxCap560311_2.Valid model_relativeHlawka320Band1BoxCap560311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560311_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_3_valid : leaf_relativeHlawka320Band1BoxCap560311_3.Valid model_relativeHlawka320Band1BoxCap560311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560311_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_4_valid : leaf_relativeHlawka320Band1BoxCap560311_4.Valid model_relativeHlawka320Band1BoxCap560311 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560311_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_5_valid : leaf_relativeHlawka320Band1BoxCap560311_5.Valid model_relativeHlawka320Band1BoxCap560311 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560311_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_6_valid : leaf_relativeHlawka320Band1BoxCap560311_6.Valid model_relativeHlawka320Band1BoxCap560311 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560311_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_7_valid : leaf_relativeHlawka320Band1BoxCap560311_7.Valid model_relativeHlawka320Band1BoxCap560311 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560311_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_8_valid : leaf_relativeHlawka320Band1BoxCap560311_8.Valid model_relativeHlawka320Band1BoxCap560311 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560311_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_9_valid : leaf_relativeHlawka320Band1BoxCap560311_9.Valid model_relativeHlawka320Band1BoxCap560311 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560311_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_10_valid : leaf_relativeHlawka320Band1BoxCap560311_10.Valid model_relativeHlawka320Band1BoxCap560311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560311_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_11_valid : leaf_relativeHlawka320Band1BoxCap560311_11.Valid model_relativeHlawka320Band1BoxCap560311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560311_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_12_valid : leaf_relativeHlawka320Band1BoxCap560311_12.Valid model_relativeHlawka320Band1BoxCap560311 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560311_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_13_valid : leaf_relativeHlawka320Band1BoxCap560311_13.Valid model_relativeHlawka320Band1BoxCap560311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560311_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_14_valid : leaf_relativeHlawka320Band1BoxCap560311_14.Valid model_relativeHlawka320Band1BoxCap560311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560311_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_15_valid : leaf_relativeHlawka320Band1BoxCap560311_15.Valid model_relativeHlawka320Band1BoxCap560311 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560311_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_16_valid : leaf_relativeHlawka320Band1BoxCap560311_16.Valid model_relativeHlawka320Band1BoxCap560311 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560311_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_17_valid : leaf_relativeHlawka320Band1BoxCap560311_17.Valid model_relativeHlawka320Band1BoxCap560311 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560311_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_18_valid : leaf_relativeHlawka320Band1BoxCap560311_18.Valid model_relativeHlawka320Band1BoxCap560311 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560311_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_19_valid : leaf_relativeHlawka320Band1BoxCap560311_19.Valid model_relativeHlawka320Band1BoxCap560311 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560311_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560311_20_valid : leaf_relativeHlawka320Band1BoxCap560311_20.Valid model_relativeHlawka320Band1BoxCap560311 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560311) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560311_20 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560311 : tree_relativeHlawka320Band1BoxCap560311.Valid model_relativeHlawka320Band1BoxCap560311 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560311_0_valid,leaf_relativeHlawka320Band1BoxCap560311_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560311_2_valid,leaf_relativeHlawka320Band1BoxCap560311_3_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560311_4_valid,leaf_relativeHlawka320Band1BoxCap560311_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560311_6_valid,leaf_relativeHlawka320Band1BoxCap560311_7_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560311_8_valid,leaf_relativeHlawka320Band1BoxCap560311_9_valid⟩⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560311_10_valid,leaf_relativeHlawka320Band1BoxCap560311_11_valid⟩,leaf_relativeHlawka320Band1BoxCap560311_12_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560311_13_valid,leaf_relativeHlawka320Band1BoxCap560311_14_valid⟩,leaf_relativeHlawka320Band1BoxCap560311_15_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560311_16_valid,leaf_relativeHlawka320Band1BoxCap560311_17_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560311_18_valid,leaf_relativeHlawka320Band1BoxCap560311_19_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560311_20_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560311 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560311.orders model_relativeHlawka320Band1BoxCap560311.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560311,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560311.orders model_relativeHlawka320Band1BoxCap560311.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560311.orders model_relativeHlawka320Band1BoxCap560311.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560311.caps j).Valid (261/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560310_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560310_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560310_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560310_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560310_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560310_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560310_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560310_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560310_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560311.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560311.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560311,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560311.signs i (model_relativeHlawka320Band1BoxCap560311.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560311 p (261/80 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridRelative131d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative131d40n128,support_relativeHlawka320Band1BoxCap560311,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560311 valid_relativeHlawka320Band1BoxCap560311
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (261/80 : ℝ)≤p) (hb : p≤(131/40 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560310 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560311 p ha hb X h he ht

#print axioms solution
