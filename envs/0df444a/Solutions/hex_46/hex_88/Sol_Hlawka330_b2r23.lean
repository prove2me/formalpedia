-- Prove2me | solution 1 for Hlawka330.b2r23
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:32:23.48583+00:00
-- url     : https://prove2.me/submissions/977dce2c-016c-4c7a-ba28-4021b740a047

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

def gridExponentsRelative547d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221560655464, 10221560655467), (10444535097487, 10444535097490), (10668910720879, 10668910720882),
  (10894675219901, 10894675219904), (11121816576839, 11121816576842), (11350323051171, 11350323051174), (11580183169294, 11580183169297),
  (11811385714768, 11811385714771), (12043919719051, 12043919719054), (12277774452691, 12277774452694), (12512939416940, 12512939416943),
  (12749404335780, 12749404335783), (12987159148316, 12987159148319), (13226194001533, 13226194001536), (13466499243380, 13466499243383),
  (13708065416175, 13708065416178), (13950883250304, 13950883250307), (14194943658195, 14194943658198), (14440237728566, 14440237728569),
  (14686756720913, 14686756720916), (14934492060241, 14934492060244), (15183435332011, 15183435332014), (15433578277306, 15433578277309),
  (15684912788189, 15684912788192), (15937430903258, 15937430903261), (16191124803374, 16191124803377), (16445986807563, 16445986807566),
  (16702009369084, 16702009369087), (16959185071638, 16959185071641), (17217506625740, 17217506625743), (17476966865217, 17476966865220),
  (17737558743841, 17737558743844), (17999275332097, 17999275332100), (18262109814058, 18262109814061), (18526055484382, 18526055484385),
  (18791105745416, 18791105745419), (19057254104408, 19057254104411), (19324494170809, 19324494170812), (19592819653681, 19592819653684),
  (19862224359188, 19862224359191), (20132702188176, 20132702188179), (20404247133835, 20404247133838), (20676853279445, 20676853279448),
  (20950514796189, 20950514796192), (21225225941046, 21225225941049), (21500981054753, 21500981054756), (21777774559826, 21777774559829),
  (22055600958657, 22055600958660), (22334454831662, 22334454831665), (22614330835491, 22614330835494), (22895223701300, 22895223701303),
  (23177128233067, 23177128233070), (23460039305966, 23460039305969), (23743951864793, 23743951864796), (24028860922434, 24028860922437),
  (24314761558386, 24314761558389), (24601648917313, 24601648917316), (24889518207657, 24889518207660), (25178364700278, 25178364700281),
  (25468183727143, 25468183727146), (25758970680047, 25758970680050), (26050721009373, 26050721009376), (26343430222890, 26343430222893),
  (26637093884577, 26637093884580)
]

def supportGridRelative547d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative547d160n64[i.val]!⟩

theorem supportGridValidRelative547d160n64 : supportGridRelative547d160n64.Valid (547/387:ℚ) (547/387:ℚ) := by
  decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (273/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2252195505927/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1545792156999/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12252195505927/10000000000000 : ℝ) ^ (273/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12252195505927/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(273/80:ℚ)) ⟨12252195505927, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6898993831463/5000000000000 : ℝ) ^ (273/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6898993831463/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(273/80:ℚ)) ⟨6898993831463, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (273/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2741339/2210000:ℚ),(3314729133/1547000000:ℚ),(361943/500000:ℚ),(2252195505927/10000000000000:ℚ),(1545792156999/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0230_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(36473/100000000:ℚ),(194131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0230_0_valid : cap_relativeHlawka330Band2Box0230_0.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0230_0) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(777930071/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(777930071/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0230_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(194131/100000000:ℚ),(194131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0230_1_valid : cap_relativeHlawka330Band2Box0230_1.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0230_1) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0230_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998029279107/10000000000000:ℚ),(351789/100000000:ℚ),(194121/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0230_2_valid : cap_relativeHlawka330Band2Box0230_2.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0230_2) (p:=(273/80:ℚ)) (caps:=![⟨(777930071/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(777930071/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0230_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(97009/50000000:ℚ),(373431/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0230_3_valid : cap_relativeHlawka330Band2Box0230_3.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0230_3) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0230_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(194131/100000000:ℚ),(1030643/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0230_4_valid : cap_relativeHlawka330Band2Box0230_4.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0230_4) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0230_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(373431/20000000:ℚ),(97009/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0230_5_valid : cap_relativeHlawka330Band2Box0230_5.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0230_5) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0230_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(1030643/100000000:ℚ),(194131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0230_6_valid : cap_relativeHlawka330Band2Box0230_6.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0230_6) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0230_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(373431/20000000:ℚ),(1030043/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0230_7_valid : cap_relativeHlawka330Band2Box0230_7.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0230_7) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0230_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000000351/5000000000000:ℚ),(1030643/100000000:ℚ),(1030643/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0230_8_valid : cap_relativeHlawka330Band2Box0230_8.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0230_8) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0230_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(1030043/100000000:ℚ),(373431/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0230_9_valid : cap_relativeHlawka330Band2Box0230_9.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0230_9) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0230 : ChartReplay 64 80 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative547d160n64 (by decide) (547/387:ℚ) 3111003708954547909886468920204023375543510203485789626855098356552808483841519644674921831538852164334738837669662908373548683297008218305184532900906187549486024479693211950707487889624357340128363329791593977583889203509070046587793213482580988772806062811055408264620485632538883251455352909192204897569225284388518414461529012576870488131611724438375062945379208443031389924288474474072597215423328342493925093818881084688869557705741993970132864397662162631612364761784167263156043574249660323687365085249937871347485556871851899897720969772164250994078772765599566445829727055296675282502374291014632860857446758753274603226165423466192306778041635874878054543261544297396561474709293510397062346657955516269622467909543688225799298816585061029011069816216831687141839558950039709362756107507442928528284210272965064708033978125818268045747041201460252662166125745865643942506267483724794933216671764726558176958982101771946256128510908020437128285307602682719214002870075509101688061856508226384947562450816941872288534261335915647077149198479614405622134968883376214732288855789160243612636135528301902978571978700090255007280222152936388070563311194073071971638355791001870212165784121906514714962067679412462479937182242242168063296078826328234321489616971146631947236280687667684857892169154226799645571117973894450615279124015243543311352523953870888862207698035078750986710184694341279457753958664651588215082970448873638519293189099383130114659612905411616933753014947894524313759138464381080240293734469782473304360861150714811147793907117917870022126166370395801313356917475361303939060730166020810919431951536831254013221678773434398092893826024103886228530584575660693745172712844478077211043356115429711290463418214697365946109271345586246700572840934131785614448303892147063405503048527522565797385868515502011041391091932659432606488609880314677439196910952567530005866447481037425356546131598576177809528430296459723861142900394981095835955174446443506282332472478376991147482974459139724480343865451136148635790646809039050162969152587835139442867 j.val
  caps := ![cap_relativeHlawka330Band2Box0230_0,cap_relativeHlawka330Band2Box0230_1,cap_relativeHlawka330Band2Box0230_2,cap_relativeHlawka330Band2Box0230_3,cap_relativeHlawka330Band2Box0230_4,cap_relativeHlawka330Band2Box0230_5,cap_relativeHlawka330Band2Box0230_6,cap_relativeHlawka330Band2Box0230_7,cap_relativeHlawka330Band2Box0230_8,cap_relativeHlawka330Band2Box0230_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0230_0 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3856270695844879172330939473042884894648087008974699372115198343697943192400526579778842123451066013934499323750752463916045122092761272733666877311446510436846882839068649029087519623671952013054766154824870214667900808563839683022218288729202817 (-245394314017276954615149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0230_1 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3857120867685071389608436549333787255139116044933047813826515280476788294362024988924755753465496957179641981240509833207815114528915202046580332796311177063333700970443638811899533657291709109602528141396591358643517690941475204444162520219881730 (-490896828749217838695447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0230_2 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3852063256878525744566560720512901705458100142428191237646238467810220712525333231826450910523058810516800558519183904036714177656270747679053268850468929347071807796079972736549673313996690958291019799444927031060464492148092969408760536173089025 (-4902531498662635467/1105000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0230_3 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3857151967721136753222592973394622733557441091607638003588525937438588610623363951151630274439021292190333048009257341586426419376379845179632391076445256148119387826744652211004845350510050506336765150108704491252579483928566430929853207597256961 (-490900788543225619840149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0230_4 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3856187554039919224516815588673494949993107951413877987549967779994989180465723082660477797739723908375534077234629782929619401098575711399551521839221831994697402994991026268583305661402758916956320886719013836677630274806240729753555676983775360 (-245389023268963779940149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0230_5 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3855408360087733187353627197925889016942831492187145184364919248110313098522347206455847186490090157950118665350139145005964825591304917746435317586665091549992447661163006881015070261263959163427195241524737167351720007540771753803444208992391296 (-490678883971814717590149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0230_6 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3853510450432842972715367348940786609424750198781654292241740741095297735721561494472851699633634907087131461020955495982274292954650752611286893400540067518566861711769521805881952210390202458997954694473361083167285730193961137797672871174791296 (-245218666642381038640149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0230_7 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3857127978497337182748337087816195911528279325627138478641767734584699033697745618761075352245370883858639566571060778546744428459722728254915107539655937877081471200050839168152993281458563138322468059026583298016092362835623101739688653411553542 (-490897735856875042990149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0230_8 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3855684978498971663451657344465200937947005229735111131680975789811022462374211960505838694964245934272554295017431714648439661280242887792197143625245102382092163946870962793766805906676907513965176461293350785211791363552426354237629659142394118 (-490714085956206897275463/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0230_9 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3857123368190483333114604510735949832065093373385413852595004655660342271661055097721576635949431021749049133964916534688217718976854134721852721015230557555781153019296335675568564243956075478412877075364477122977111782454156516510329552825294978 (-245448575681140909240149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0230_10 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3852896055415488555186058606502379674654254213710710818716292047682728700957195331011213023489193447417911219580366856724545113689722989110260229522177616103013518359535012655059124039403367893765455851262793241687712379131606665400936137659240578 (-9807182822691345753/2210000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0230_11 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3852258270253756622171295111863665977923416663066624630293540196411467231446533883069908587195015603940691815860428101092414981212707008815231231199191568544540131566626670129636750579700380411946555631583153137470959201931184412762878239950295170 (-490277966583846636725463/110500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0230 : ChartTree 80 10 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band2Box0230_0)
                (.leaf leaf_relativeHlawka330Band2Box0230_1))
              (.leaf leaf_relativeHlawka330Band2Box0230_2))
            (.leaf leaf_relativeHlawka330Band2Box0230_3))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0230_4)
              (.leaf leaf_relativeHlawka330Band2Box0230_5))
            (.leaf leaf_relativeHlawka330Band2Box0230_6)))
        (.leaf leaf_relativeHlawka330Band2Box0230_7))
      (.leaf leaf_relativeHlawka330Band2Box0230_8))
    (.split 2 true
      (.split 1 false
        (.leaf leaf_relativeHlawka330Band2Box0230_9)
        (.leaf leaf_relativeHlawka330Band2Box0230_10))
      (.leaf leaf_relativeHlawka330Band2Box0230_11))

private def supportIndex_relativeHlawka330Band2Box0230 {n : ℕ} (start : ℕ) (h : start+n≤80)
    (j : Fin n) : Fin 80 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0230_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0230.support (supportIndex_relativeHlawka330Band2Box0230 0 (by decide) j)).witness).Valid supportGridRelative547d160n64 (547/387:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0230_through80 : ∀ j : Fin 16, ((model_relativeHlawka330Band2Box0230.support (supportIndex_relativeHlawka330Band2Box0230 64 (by decide) j)).witness).Valid supportGridRelative547d160n64 (547/387:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0230 : ∀ j, ((model_relativeHlawka330Band2Box0230.support j).witness).Valid supportGridRelative547d160n64 (547/387:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0230 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0230_through64 a
    rwa [hEq] at hValid
  by_cases ht80 : j.val<80
  · let a : Fin 16 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0230 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0230_through80 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0230_0_valid : leaf_relativeHlawka330Band2Box0230_0.Valid model_relativeHlawka330Band2Box0230 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0230) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0230_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0230_1_valid : leaf_relativeHlawka330Band2Box0230_1.Valid model_relativeHlawka330Band2Box0230 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0230) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0230_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0230_2_valid : leaf_relativeHlawka330Band2Box0230_2.Valid model_relativeHlawka330Band2Box0230 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0230_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0230_3_valid : leaf_relativeHlawka330Band2Box0230_3.Valid model_relativeHlawka330Band2Box0230 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0230_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0230_4_valid : leaf_relativeHlawka330Band2Box0230_4.Valid model_relativeHlawka330Band2Box0230 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0230_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0230_5_valid : leaf_relativeHlawka330Band2Box0230_5.Valid model_relativeHlawka330Band2Box0230 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0230_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0230_6_valid : leaf_relativeHlawka330Band2Box0230_6.Valid model_relativeHlawka330Band2Box0230 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0230_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0230_7_valid : leaf_relativeHlawka330Band2Box0230_7.Valid model_relativeHlawka330Band2Box0230 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0230) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0230_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0230_8_valid : leaf_relativeHlawka330Band2Box0230_8.Valid model_relativeHlawka330Band2Box0230 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0230) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0230_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0230_9_valid : leaf_relativeHlawka330Band2Box0230_9.Valid model_relativeHlawka330Band2Box0230 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0230) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0230_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0230_10_valid : leaf_relativeHlawka330Band2Box0230_10.Valid model_relativeHlawka330Band2Box0230 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0230) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0230_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0230_11_valid : leaf_relativeHlawka330Band2Box0230_11.Valid model_relativeHlawka330Band2Box0230 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0230) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0230_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0230 : tree_relativeHlawka330Band2Box0230.Valid model_relativeHlawka330Band2Box0230 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0230_0_valid,leaf_relativeHlawka330Band2Box0230_1_valid⟩,leaf_relativeHlawka330Band2Box0230_2_valid⟩,leaf_relativeHlawka330Band2Box0230_3_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0230_4_valid,leaf_relativeHlawka330Band2Box0230_5_valid⟩,leaf_relativeHlawka330Band2Box0230_6_valid⟩⟩,leaf_relativeHlawka330Band2Box0230_7_valid⟩,leaf_relativeHlawka330Band2Box0230_8_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0230_9_valid,leaf_relativeHlawka330Band2Box0230_10_valid⟩,leaf_relativeHlawka330Band2Box0230_11_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0230 (p : ℝ) (hpa : (273/80 : ℝ)≤p) (hpb : p≤(547/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0230.orders model_relativeHlawka330Band2Box0230.signs := by
    simpa only [model_relativeHlawka330Band2Box0230,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0230.orders model_relativeHlawka330Band2Box0230.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0230.orders model_relativeHlawka330Band2Box0230.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0230.caps j).Valid (273/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0230_0_valid
    · exact cap_relativeHlawka330Band2Box0230_1_valid
    · exact cap_relativeHlawka330Band2Box0230_2_valid
    · exact cap_relativeHlawka330Band2Box0230_3_valid
    · exact cap_relativeHlawka330Band2Box0230_4_valid
    · exact cap_relativeHlawka330Band2Box0230_5_valid
    · exact cap_relativeHlawka330Band2Box0230_6_valid
    · exact cap_relativeHlawka330Band2Box0230_7_valid
    · exact cap_relativeHlawka330Band2Box0230_8_valid
    · exact cap_relativeHlawka330Band2Box0230_9_valid
  have hExtra : model_relativeHlawka330Band2Box0230.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0230.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0230,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0230.signs i (model_relativeHlawka330Band2Box0230.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0230 p (273/80 : ℝ) (547/160:ℚ) (547/387:ℚ) supportGridRelative547d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative547d160n64,support_relativeHlawka330Band2Box0230,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0230 valid_relativeHlawka330Band2Box0230
private def model_relativeHlawka330Band2Box0231 : ChartReplay 64 59 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative547d160n64 (by decide) (547/387:ℚ) 1533733621918051178029995906415207929839491337959770473178524971543926122336564298051503318333415469722950148515702494006307299807243929138439834401812249178675930863905668176560457679852084700357249975091371797267527979509863730120865888955662174231446455420827877652169786624504956778258356796220492831929024103120662554938290190705706955504317744626828238661554140399474194997034573141369722287868431912495215337614017640148895107303794574176556755247851071109623361010893973929359218090273322550493568440950743372355206319854519558654250214339535703962140332615210570814065411440597863557070204364359603910485435033963033380062541821202625887689342865469108020661966663185196546678826986646698413287227458636034989144636550879912309744931335752866216537471750853712529832850763254726857228043290768837996093311958662351755412848067380009251423704203645483301092211890729905423172405564639652588616048585963598470772950455300892202649800282310351328982941117443205931554712387112497015809595882130256794512475305462516750897181015683892410318603055311618425651749498285752003756891647812892152386753677232984366606551082680613675445246021956288692314264140211082365018703599830613854998567999107194079036871507545864126793237820260303581756618421884324203823273014980427568483458307021558881485099404541408140512341028014518637836280811854799768366413883882198548421944734229197234594207623535369090552116048679274406527494588095526254850968555982061556232224985250262730268982120718666504802851437878373265098040293053301933 j.val
  caps := ![cap_relativeHlawka330Band2Box0230_1,cap_relativeHlawka330Band2Box0230_5,cap_relativeHlawka330Band2Box0230_6,cap_relativeHlawka330Band2Box0230_9,cap_relativeHlawka330Band2Box0230_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0231_0 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 3857089142522652033345436909239347011658377290648034243264918761371262094511152029614763118416268537291460146683386575593435167175144028982362290436786396749398015971891063760943389681423118116234254797803181507066082264986772388301000788770001152 (-490892797059011166490149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0231_1 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 3852126108123941644050007348484786115385276278660000592933137886708224350675749786033662914295221038324540389591463448681132553510553708511725174309625506194560936927150004516081694615601811762907899622530382740314662084851604540864063823254884608 (-490261143972328610070447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0231_2 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 3856683201097119381981690543962625117152224974113102859615488140036234323287647936513215805777755727362278846085937034415942201466505486934639548834165409051874354446641823186947690800734620060492226839141973477948559874736884986921137058144555264 (-245420567665595317990149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0231_3 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 3856991674905433966675583566708963345339072483456954320604461536310762322083448597946724368316554605761515375508400657530573872110682945079979398682683480984809562022899715939408919359591588944321249065410609527869007169941604380554037346316259456 (-490880402791498150620447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0231_4 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 3856383166494571006446501974940942343932799404591894151633876074346943488450734698887885977550485856126576292888902595514984246547118961355336674152214111511658054786468751467560428067226483291563947393578054967964579438820643527988034751502979330 (-490802948848805589940149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0231_5 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 3853910661533473011637115568343225934495135947659992413335486504037234265769626413433156368278680310649907625426400560277631820577490069425675615571605071253292956825779671380659845672408293276754435441550134573178333810586487409592824661464289538 (-122622066296800218603903/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0231_6 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 3857124305880013069762623491021010835199043250654748079042010743153340138844447489590687602824966421385676066247514328802721390968555874538849914781925037889895640321248367957685170981541596181395500650056105970334847400480759860275330836632199298 (-490897269887351193120447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0231_7 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 3854861713138894026641917369972994303185921949631282480053633093941003498771204362208224934166525290803188818951006925797376512989034977661151375438932186785556709297773821347887241979681880048147791827737481032343387946916253448598158232630886530 (-490609313490721253590149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0231_8 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 3854224396821925717746423307063909838370992683831361302065228235400929597828853020883268947109115356326744412812195260793706885064496773934249207827918135184440880592879820467558179852009085771623404244554083918916417662719662109878494103546765442 (-490528199722472114809851/110500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0231 : ChartTree 59 5 :=
  .split 0 true
    (.split 1 true
      (.split 2 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0231_0)
              (.leaf leaf_relativeHlawka330Band2Box0231_1))
            (.leaf leaf_relativeHlawka330Band2Box0231_2))
          (.leaf leaf_relativeHlawka330Band2Box0231_3))
        (.leaf leaf_relativeHlawka330Band2Box0231_4))
      (.leaf leaf_relativeHlawka330Band2Box0231_5))
    (.split 1 true
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band2Box0231_6)
        (.leaf leaf_relativeHlawka330Band2Box0231_7))
      (.leaf leaf_relativeHlawka330Band2Box0231_8))

private theorem support_relativeHlawka330Band2Box0231 : ∀ j, ((model_relativeHlawka330Band2Box0231.support j).witness).Valid supportGridRelative547d160n64 (547/387:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0231_0_valid : leaf_relativeHlawka330Band2Box0231_0.Valid model_relativeHlawka330Band2Box0231 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0231) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0231_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0231_1_valid : leaf_relativeHlawka330Band2Box0231_1.Valid model_relativeHlawka330Band2Box0231 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0231) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0231_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0231_2_valid : leaf_relativeHlawka330Band2Box0231_2.Valid model_relativeHlawka330Band2Box0231 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0231) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0231_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0231_3_valid : leaf_relativeHlawka330Band2Box0231_3.Valid model_relativeHlawka330Band2Box0231 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0231) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0231_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0231_4_valid : leaf_relativeHlawka330Band2Box0231_4.Valid model_relativeHlawka330Band2Box0231 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0231) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0231_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0231_5_valid : leaf_relativeHlawka330Band2Box0231_5.Valid model_relativeHlawka330Band2Box0231 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0231) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0231_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0231_6_valid : leaf_relativeHlawka330Band2Box0231_6.Valid model_relativeHlawka330Band2Box0231 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0231) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0231_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0231_7_valid : leaf_relativeHlawka330Band2Box0231_7.Valid model_relativeHlawka330Band2Box0231 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0231) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0231_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0231_8_valid : leaf_relativeHlawka330Band2Box0231_8.Valid model_relativeHlawka330Band2Box0231 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0231) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka330Band2Box0231_8 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0231 : tree_relativeHlawka330Band2Box0231.Valid model_relativeHlawka330Band2Box0231 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0231_0_valid,leaf_relativeHlawka330Band2Box0231_1_valid⟩,leaf_relativeHlawka330Band2Box0231_2_valid⟩,leaf_relativeHlawka330Band2Box0231_3_valid⟩,leaf_relativeHlawka330Band2Box0231_4_valid⟩,leaf_relativeHlawka330Band2Box0231_5_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0231_6_valid,leaf_relativeHlawka330Band2Box0231_7_valid⟩,leaf_relativeHlawka330Band2Box0231_8_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0231 (p : ℝ) (hpa : (273/80 : ℝ)≤p) (hpb : p≤(547/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0231.orders model_relativeHlawka330Band2Box0231.signs := by
    simpa only [model_relativeHlawka330Band2Box0231,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0231.orders model_relativeHlawka330Band2Box0231.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0231.orders model_relativeHlawka330Band2Box0231.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0231.caps j).Valid (273/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0230_1_valid
    · exact cap_relativeHlawka330Band2Box0230_5_valid
    · exact cap_relativeHlawka330Band2Box0230_6_valid
    · exact cap_relativeHlawka330Band2Box0230_9_valid
    · exact cap_relativeHlawka330Band2Box0230_8_valid
  have hExtra : model_relativeHlawka330Band2Box0231.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0231.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0231,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0231.signs i (model_relativeHlawka330Band2Box0231.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0231 p (273/80 : ℝ) (547/160:ℚ) (547/387:ℚ) supportGridRelative547d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative547d160n64,support_relativeHlawka330Band2Box0231,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0231 valid_relativeHlawka330Band2Box0231
private def cap_relativeHlawka330Band2Box0232_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4979100096439/5000000000000:ℚ),(1866067/100000000:ℚ),(1866067/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0232_5_valid : cap_relativeHlawka330Band2Box0232_5.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0232_5) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0232 : ChartReplay 64 90 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative547d160n64 (by decide) (547/387:ℚ) 25218847090745970958161589853014005767236055758009480778109706612891346268467447748991257946068530437584532877860850572594995031869610643836678172011119772484772979013981215972586538075989053380719363303223266669614336538744171096546350785814210605762513434791098923595065614296355183565914581148325436962478811285111125060906406446647597036240331952325588388776783825970585763733746269317739648785246443774606294828031090940769214866268151989334700866974019466512678411521840765699414945547095168116208291209644090624157446071531017715340351053448702150834801272901348821106496311977008194360272692251359405740643861311429504450107939150281714185164134239932833816040508011720940773684608369711722412504660899945403674025534387701697857348133245457607989391383333274100914453533834199314767220637862118780533963731495503269227069744092824574577636004779841048697057392725861410859138527473164022334647049531844745798972840268476917203138239795288918227265592552686842952024754162430495673044847635682660379870379472543166458347161847521862853845627983488803642844222834163821898718014124658737273807253454266784619767782506462303080237423731167078703753655503267629284740921173398798477049675936854217458386974068643882350925268791320766628592809263239664435230802531054472307230258775218892643801512853747900354598143893948783139724040154032192045646446121388701848740509749095792986314471117201710851306516193683038578710654404668365597248551062314065622838110220877379750079771902369326169580899112603105813908101172154203559769424548561034859840914401970793123732732491471128887972490473747983765494991713916644381620504963572168912666896665188359883114522225548572700645696198254422908604506178379042894176931629167377274117660324118231091318776265972944024440311111897966339585360445597092739242251658385837100466652316151645450202154220942047659621348044831063182344090630601530721343668141683333616390211575640830682832528640943684003186969754373269354089638873241592956950310125751820094772965096511666139311172409440717312229393632447484078768828433870030443762678158741142273006328573641559022883838840326242174553860880838926380906143967872611037107956758008775047412747167254215930585420454550078048299683951011490316348177725956468495705650993846259420142405061516265253222619954944559540699758345210432803758632121 j.val
  caps := ![cap_relativeHlawka330Band2Box0230_8,cap_relativeHlawka330Band2Box0230_6,cap_relativeHlawka330Band2Box0230_4,cap_relativeHlawka330Band2Box0230_1,cap_relativeHlawka330Band2Box0230_5,cap_relativeHlawka330Band2Box0232_5,cap_relativeHlawka330Band2Box0230_9,cap_relativeHlawka330Band2Box0230_7,cap_relativeHlawka330Band2Box0230_3]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0232_0 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3857087397378249632589316472251057552496138138162948253267320879876674941932918967623359204749193153347785632279781692252117262670928165670006349638267176771115647492413861111375434415647613426963437439957730547592602298979521230030398801706979584 (-490892568849610649624537/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0232_1 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3856585577198312676301559118003342085804911472160031827299026520743795774388054866312543945756478020301338696813262310693778796736441261178336092062439813823309705991528893297684415040118456158031487001086117683382891577357548899647836579274133763 (-490828703176925136420447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0232_2 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3852992533249314539006794873601587173513357487521903903466065760271349258568614291019460012442074221083104057670308397097058907456430821138164369576169895667737673369691210133482769013574878108774249442692649681661195981647223359575561842077720704 (-9807428268775999497/2210000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0232_3 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3857128265013582217700157719192927565448664793389530250820397506703427123271244854826703235161476829262705098008381217163891619832188750987424070814280467565634877974396458913524411770093164046168927806967170596090175972454875048500202907181748483 (-490897774025037371729553/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0232_4 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3854131904168600949931895202165470337785596784803411220309765224639038804489734551832600764983666499399119834516887157563796727192267420753823172081064356101065789132417561963684194239899328683397008848447860066572448003385291125398031880867823744 (-490516431961679035920447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0232_5 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3855988451296462397381429957787090145781133215950064107154682320116219910896945793473709999750061799314306077883520310756294664714254086594408284644860678521771330099342250107151937809015461540837200884444632834413207881179190122979933757788623105 (-490752710423848717840149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0232_6 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3856399341638956661996848260772482075220001951770608554992442839103017508638414997054503404361122135723978127635790187901062467567315198909484019714520075094238005727166227814134150059259626802140022002297607270286060338484785045906117430246084865 (-98161000185580418515179/22100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0232_7 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3857098024526252181080008299354221850835755908371227542228741479403526758280424240560724870572494764815582410352821997189122404758832531388653622412084343340723182757231411651855597105619149008202165661588104363253529923818136120390905192168083586 (-1227234821605950243/276250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0232_8 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3853266130216513860993839853934106001185075764185159053950090285334189293016579754749499549235918401311856071145389273256341067950269599193270222582167220463212392732481767915103532856395395313246988019821798186347631923814959323324664673804980480 (-490406237948850439525463/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0232_9 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3855525961982906674333105172133772344824868815323989899510964012020605066945191716285249909104773584798359442485863290690526235822317966607424135012036333026971865832073716541394186075378673642964795904747221580128872582018277739145621422117720322 (-245346922030859808465149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0232_10 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3856121108317972250903006298530612237162079668675030764518824901675610467614893352377950577900509588256334504467704544977717667123036727613567848523756903172978656436611765406938463489683086542095405198196093742571051143161992086523125697212289282 (-122692397623566086366511/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0232_11 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3856773271385825698729325725016682007515489664742162883193265926082164937148880364077412712403845095204724968107245537732235202627553668638372309534372371049193672402677803323830622864987632058249650298295754996618529749241659608153862440519438594 (-122713148675083026754011/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0232_12 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3856841332017518077487477838177929365378472058283647290997378873865887978616128492966918341895036065423613373079017115593631648083283235213052076840840553937227394301559851988958063398910823485290835147972460246451068399035260145603121348819656832 (-490861258323005170609851/110500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0232 : ChartTree 90 9 :=
  .split 1 true
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band2Box0232_0)
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0232_1)
              (.leaf leaf_relativeHlawka330Band2Box0232_2))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0232_3)
              (.leaf leaf_relativeHlawka330Band2Box0232_4)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0232_5)
            (.leaf leaf_relativeHlawka330Band2Box0232_6)))
        (.leaf leaf_relativeHlawka330Band2Box0232_7)))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band2Box0232_8)
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0232_9)
            (.leaf leaf_relativeHlawka330Band2Box0232_10))
          (.leaf leaf_relativeHlawka330Band2Box0232_11))
        (.leaf leaf_relativeHlawka330Band2Box0232_12)))

private def supportIndex_relativeHlawka330Band2Box0232 {n : ℕ} (start : ℕ) (h : start+n≤90)
    (j : Fin n) : Fin 90 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0232_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0232.support (supportIndex_relativeHlawka330Band2Box0232 0 (by decide) j)).witness).Valid supportGridRelative547d160n64 (547/387:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0232_through90 : ∀ j : Fin 26, ((model_relativeHlawka330Band2Box0232.support (supportIndex_relativeHlawka330Band2Box0232 64 (by decide) j)).witness).Valid supportGridRelative547d160n64 (547/387:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0232 : ∀ j, ((model_relativeHlawka330Band2Box0232.support j).witness).Valid supportGridRelative547d160n64 (547/387:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0232 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0232_through64 a
    rwa [hEq] at hValid
  by_cases ht90 : j.val<90
  · let a : Fin 26 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0232 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0232_through90 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0232_0_valid : leaf_relativeHlawka330Band2Box0232_0.Valid model_relativeHlawka330Band2Box0232 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0232) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0232_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0232_1_valid : leaf_relativeHlawka330Band2Box0232_1.Valid model_relativeHlawka330Band2Box0232 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0232) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0232_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0232_2_valid : leaf_relativeHlawka330Band2Box0232_2.Valid model_relativeHlawka330Band2Box0232 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0232) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0232_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0232_3_valid : leaf_relativeHlawka330Band2Box0232_3.Valid model_relativeHlawka330Band2Box0232 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0232) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0232_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0232_4_valid : leaf_relativeHlawka330Band2Box0232_4.Valid model_relativeHlawka330Band2Box0232 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0232) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0232_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0232_5_valid : leaf_relativeHlawka330Band2Box0232_5.Valid model_relativeHlawka330Band2Box0232 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0232) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0232_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0232_6_valid : leaf_relativeHlawka330Band2Box0232_6.Valid model_relativeHlawka330Band2Box0232 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0232) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0232_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0232_7_valid : leaf_relativeHlawka330Band2Box0232_7.Valid model_relativeHlawka330Band2Box0232 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0232) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band2Box0232_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0232_8_valid : leaf_relativeHlawka330Band2Box0232_8.Valid model_relativeHlawka330Band2Box0232 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0232) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0232_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0232_9_valid : leaf_relativeHlawka330Band2Box0232_9.Valid model_relativeHlawka330Band2Box0232 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0232) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0232_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0232_10_valid : leaf_relativeHlawka330Band2Box0232_10.Valid model_relativeHlawka330Band2Box0232 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0232) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0232_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0232_11_valid : leaf_relativeHlawka330Band2Box0232_11.Valid model_relativeHlawka330Band2Box0232 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0232) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0232_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0232_12_valid : leaf_relativeHlawka330Band2Box0232_12.Valid model_relativeHlawka330Band2Box0232 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0232) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0232_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0232 : tree_relativeHlawka330Band2Box0232.Valid model_relativeHlawka330Band2Box0232 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band2Box0232_0_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0232_1_valid,leaf_relativeHlawka330Band2Box0232_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0232_3_valid,leaf_relativeHlawka330Band2Box0232_4_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0232_5_valid,leaf_relativeHlawka330Band2Box0232_6_valid⟩⟩,leaf_relativeHlawka330Band2Box0232_7_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0232_8_valid,⟨⟨⟨leaf_relativeHlawka330Band2Box0232_9_valid,leaf_relativeHlawka330Band2Box0232_10_valid⟩,leaf_relativeHlawka330Band2Box0232_11_valid⟩,leaf_relativeHlawka330Band2Box0232_12_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0232 (p : ℝ) (hpa : (273/80 : ℝ)≤p) (hpb : p≤(547/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0232.orders model_relativeHlawka330Band2Box0232.signs := by
    simpa only [model_relativeHlawka330Band2Box0232,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0232.orders model_relativeHlawka330Band2Box0232.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0232.orders model_relativeHlawka330Band2Box0232.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0232.caps j).Valid (273/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0230_8_valid
    · exact cap_relativeHlawka330Band2Box0230_6_valid
    · exact cap_relativeHlawka330Band2Box0230_4_valid
    · exact cap_relativeHlawka330Band2Box0230_1_valid
    · exact cap_relativeHlawka330Band2Box0230_5_valid
    · exact cap_relativeHlawka330Band2Box0232_5_valid
    · exact cap_relativeHlawka330Band2Box0230_9_valid
    · exact cap_relativeHlawka330Band2Box0230_7_valid
    · exact cap_relativeHlawka330Band2Box0230_3_valid
  have hExtra : model_relativeHlawka330Band2Box0232.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0232.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0232,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0232.signs i (model_relativeHlawka330Band2Box0232.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0232 p (273/80 : ℝ) (547/160:ℚ) (547/387:ℚ) supportGridRelative547d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative547d160n64,support_relativeHlawka330Band2Box0232,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0232 valid_relativeHlawka330Band2Box0232
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (273/80 : ℝ)≤p) (hb : p≤(547/160 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0230 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0231 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0232 p ha hb X h he ht

#print axioms solution
