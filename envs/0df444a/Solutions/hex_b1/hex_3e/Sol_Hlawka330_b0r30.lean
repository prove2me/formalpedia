-- Prove2me | solution 1 for Hlawka330.b0r30
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:09:44.5013+00:00
-- url     : https://prove2.me/submissions/f8836f73-9b8a-4daf-a29b-1bd9fcb19854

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

def gridExponentsRelative531d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224386715058, 10224386715061), (10450267204068, 10450267204071), (10677628551779, 10677628551782),
  (10906458146352, 10906458146355), (11136743667857, 11136743667860), (11368473077369, 11368473077372), (11601634606625, 11601634606628),
  (11836216748199, 11836216748202), (12072208246166, 12072208246169), (12309598087229, 12309598087232), (12548375492264, 12548375492267),
  (12788529908283, 12788529908286), (13030051000761, 13030051000764), (13272928646332, 13272928646335), (13517152925813, 13517152925816),
  (13762714117546, 13762714117549), (14009602691036, 14009602691039), (14257809300874, 14257809300877), (14507324780924, 14507324780927),
  (14758140138757, 14758140138760), (15010246550325, 15010246550328), (15263635354862, 15263635354865), (15518298049991, 15518298049994),
  (15774226287037, 15774226287040), (16031411866528, 16031411866531), (16289846733879, 16289846733882), (16549522975245, 16549522975248),
  (16810432813539, 16810432813542), (17072568604605, 17072568604608), (17335922833538, 17335922833541), (17600488111140, 17600488111143),
  (17866257170518, 17866257170521), (18133222863799, 18133222863802), (18401378158974, 18401378158977), (18670716136853, 18670716136856),
  (18941229988133, 18941229988136), (19212913010563, 19212913010566), (19485758606225, 19485758606228), (19759760278892, 19759760278895),
  (20034911631489, 20034911631492), (20311206363642, 20311206363645), (20588638269303, 20588638269306), (20867201234463, 20867201234466),
  (21146889234934, 21146889234937), (21427696334211, 21427696334214), (21709616681400, 21709616681403), (21992644509218, 21992644509221),
  (22276774132047, 22276774132050), (22561999944066, 22561999944069), (22848316417427, 22848316417430), (23135718100498, 23135718100501),
  (23424199616156, 23424199616159), (23713755660134, 23713755660137), (24004380999418, 24004380999421), (24296070470695, 24296070470698),
  (24588818978843, 24588818978846), (24882621495469, 24882621495472), (25177473057493, 25177473057496), (25473368765765, 25473368765768),
  (25770303783733, 25770303783736), (26068273336139, 26068273336142), (26367272707761, 26367272707764), (26667297242183, 26667297242186),
  (26968342340610, 26968342340613)
]

def supportGridRelative531d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative531d160n64[i.val]!⟩

theorem supportGridValidRelative531d160n64 : supportGridRelative531d160n64.Valid (531/371:ℚ) (531/371:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (53/16 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (581888969909/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1605186443587/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3081888969909/2500000000000 : ℝ) ^ (53/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3081888969909/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(53/16:ℚ)) ⟨3081888969909, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13932742323223/10000000000000 : ℝ) ^ (53/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13932742323223/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(53/16:ℚ)) ⟨13932742323223, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (53/16 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(70169279/58300000:ℚ),(258358449/116600000:ℚ),(22401/31250:ℚ),(581888969909/2500000000000:ℚ),(1605186443587/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0300_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004569/10000000000000:ℚ),(246203/100000000:ℚ),(304783/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0300_0_valid : cap_relativeHlawka330Band0Box0300_0.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0300_0) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0300_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004569/10000000000000:ℚ),(304783/25000000:ℚ),(246203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0300_1_valid : cap_relativeHlawka330Band0Box0300_1.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0300_1) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0300_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004569/10000000000000:ℚ),(246203/100000000:ℚ),(246203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0300_2_valid : cap_relativeHlawka330Band0Box0300_2.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0300_2) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0300_3 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9985676746137/10000000000000:ℚ),(21751/1562500:ℚ),(61507/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0300_3_valid : cap_relativeHlawka330Band0Box0300_3.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0300_3) (p:=(53/16:ℚ)) (caps:=![⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(39067598313/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39067598313/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0300_4 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4977838459213/5000000000000:ℚ),(598411/20000000:ℚ),(122767/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0300_4_valid : cap_relativeHlawka330Band0Box0300_4.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0300_4) (p:=(53/16:ℚ)) (caps:=![⟨(39067598313/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39067598313/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0300_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975676796137/10000000000000:ℚ),(61507/25000000:ℚ),(109603/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0300_5_valid : cap_relativeHlawka330Band0Box0300_5.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0300_5) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0300_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9975676796137/10000000000000:ℚ),(109603/5000000:ℚ),(61507/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0300_6_valid : cap_relativeHlawka330Band0Box0300_6.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0300_6) (p:=(53/16:ℚ)) (caps:=![⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0300_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9975676792069/10000000000000:ℚ),(109603/5000000:ℚ),(1218269/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0300_7_valid : cap_relativeHlawka330Band0Box0300_7.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0300_7) (p:=(53/16:ℚ)) (caps:=![⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0300_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975676792069/10000000000000:ℚ),(1218269/100000000:ℚ),(109603/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0300_8_valid : cap_relativeHlawka330Band0Box0300_8.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0300_8) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0300_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2487847542969/2500000000000:ℚ),(2190509/100000000:ℚ),(2190509/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0300_9_valid : cap_relativeHlawka330Band0Box0300_9.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0300_9) (p:=(53/16:ℚ)) (caps:=![⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0300 : ChartReplay 64 120 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative531d160n64 (by decide) (531/371:ℚ) 24192994379302047184848799830481159241352799715367328420825443284186446015725369836971523873805783326213223560471821560468041865728403359373532263552807361084475189045500561125539163440967816885449289074894857109840171390402445210131056194630913586245775476838762837380025540623066505666024735424527507174413284159390591717585174305832707638761078063339277326783040818096548573241096406413506583654741316472971352486324093463815307405403510492512332394269248996828520974875922397086698217623668370213288843452474402821710112223661644955365706835074056999076344625592907201761101490982414890892148963909557937171803701448334048319645933093280556962498470810943762925478982801494885610901402293671204665514146143878495643755843142813395909296429575102822789746625411844736435369526931703725410942358465003903671826532655499250585411609827489259476732725806079327297099135370714320533940793790475274513346510949597846298216645337625001503367753710360292570152035839819145250960788436673185864245775807923479682369878936895845197829975629732873763118417264045899847099666864364337683805988664718887863428172400755039546950682477952768149993284767237091721123996750385178433827640928770084024036878272444583912369267720360994581269925902671189751614663763302291236093756837496072957133609670703277490627042878145893110012859026404782513830744031824262702700531876389315662699120011715046425144938861799956066436888444870139726942043193730879187073674368026111949387032227692648321428519341311920137187634477001053644549809700718116596039491724223437668185393098957676983746780893605003128301014873406603197901275550915421374526540216091110047145248431890231443602741321226445415762354117216067179587213549762347163044601742352664533739326789054590335337212222991321677554043984656857987831945324171025460713604715502536891697404176090234430629574891312704036346832485897770531671332144753277086486324811315582597020515349662109492212959017874157887380733269260876896091660371110960029061235541184918371956661302587025988998877275868139243447449389533585233186476995278657860752384792509717012920054152160119486934020976313265157435470937909135325021288050638334219392862838253045094237394820574054074795643984914072794436132038537534233060786845370466936010053612302762829973606608350977271679696272520744847051442444689160060411651231594578984107852159365649714950622377380825050259926850147097673476421246038909412162983600465515579911901211337640783012662694312438360400049885209147569261392370594521470187953372588403700587795768209213961084191864712142586603029198607692125654385569026736406328913036231497989931670114226904922568643691260215880401127936685797327863577745606804846904959945694671595390540234493767056917836685872629574815764787310095352780601688787111778858330355297440335012185426086800175170208896039119342532705990561022413579486803979546470253587953755194046727784537820463780413419876876906688899451715996312858225136321427905880897920246990125807856254194835213758741227176794977933645238684639564256324452728093971752634858460632779513123313128083079905198720040843604522306112072207 j.val
  caps := ![cap_relativeHlawka330Band0Box0300_0,cap_relativeHlawka330Band0Box0300_1,cap_relativeHlawka330Band0Box0300_2,cap_relativeHlawka330Band0Box0300_3,cap_relativeHlawka330Band0Box0300_4,cap_relativeHlawka330Band0Box0300_5,cap_relativeHlawka330Band0Box0300_6,cap_relativeHlawka330Band0Box0300_7,cap_relativeHlawka330Band0Box0300_8,cap_relativeHlawka330Band0Box0300_9]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0300_0 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3664909491097749220663102834033390061512957427055424883191036930268211133916762214822589535038384346497267482665247648919462397437177051264238246824288729176315462236673955524880515017750085510194477144500176281831791117451628618442480931762835712 (-1230457237897940192447611/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_1 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3664930432830577699132686380766399673850556610245425181275131503744175519635701119098606559806584440357321091893595704726804107057906786222844718274630018084953736954377668648677599411500472034315231836865093869261908278105869775783846711455355138 (-1230464260032524534797611/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_2 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3662912368681238944778588697973186666741267416062082338413203348825539330349002693287244339118773047713138804729446921287131692611400802767402030092601644386912027485302194117529552972686989417016365852035498366045842426603312574815600465492021506 (-614893356924219734636647/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_3 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3659473210002823796414985166191407177764051585448636811295713763279509796082690058263408846069803865114387932554289942545391767450649305715244620649656446211397491398629400749912614357285539507625030501348238567432123392462427282937024845194752130 (-1228632044329782924897611/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_4 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3665209994545062294236112159144904258931999015851266873894718752449745009818898490028158989274539955384826185099886184971387047716544093392197265033269659883765466364769718074316408550957049351166750507753000888341570150116361518439103324836040962 (-1230558110436393523385003/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_5 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3663782284095415884441783079661948878593001996929278720178569625877627607202656582731051829556820656510875217320475928140968999848471626977724980479298696132922147874692446379344258013128484698882257334886089379902266074982514746703448499254694146 (-1230078761847372961375683/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_6 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3660700098611542679950741928347084070313275737804187738234552668001520459602243918111966849383875877458250281196347226839316698007706001137214594133916604182190136108931697584007410888163341343742407289938446223123656359936219989087179681575964802 (-1229043932897152731405009/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_7 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3654014971344747570242181654036596901100651327074474605021667706912316826960862640720473584733794264542481866574587392400621923464912132682947748721000808476969241541534706797136185482991485269105426103701665158208649700204625935130833703131709568 (-1226799471781661609202389/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_8 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3664473100809434766453906611459088404509943242680954277495312662903732323509456881035041073042682701948275314328837784744735856384759922304714231535009900442815602345288743066989534451957743417568370714302264332430398730637056856367598989836001408 (-1230310691786321917185003/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_9 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3662507182616716213418320210645844441532535818703351933607151054522714498093843411432037405705526815632975195886499371773170343984163671216322408995173631577548193735719667566211169374534833269851848925051612324057472878276524170748063373192302848 (-614825322910765905328861/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_10 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3663847974456352031536336461972146236247170349341897646938871910120507872779312716975538291124092377404725467499341239001274751144213148870366074265002865017809052244537201481794288007773615214335459047386002283268859296299355214467355926119813376 (-615050403292755341066307/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_11 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3664353363065887839553114947491643777668804982816420513263588970146251831397722703153008837906559980132797661285797054646249637349652301348906792579449212559940002062836980591458065073101298662631150285025596565923126868482500102133416742439063808 (-615135242493420164616307/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_12 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3665187125339311717025380635103717255600722070652086443836094616010023741939434366225039214489876249547033447204036275942520213542500341800987253521864556858363659163280569005164651887621729249385460593715315500217476006000050383903716507462873216 (-1230550416671740200360111/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_13 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3663586411171450427038675972597173070489533363536987653527635117391050135172230343847591416664700651342670693025316428085210493137479766979520159586174240609539110240182248258445527780901771519185151474147382304195213900443412999874959552586944769 (-1230012989851846165189781/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_14 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3664340469834855628555900052620777259431204230126799654805984489743851998422816328885159224969523250953400831591690543784202459614790249175321921674443844047030468541276419360397104762252003879284506029627546083260530521454923559930974149370155265 (-307566546157640774832211/72875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_15 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3664702574274878497720548424995164403780480777427557929336125550240064891959518510289809954191401198723519702734602019230577339797169939299957715938157089527223662564670304604655651149561117859074804782751155415509838235072590939770217339755401473 (-1230387740287731023614997/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_16 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3664132693463249790861876464253048346699869048287724503033973388953013732613577891349692528912069956202674916403749557760530925117126827081024076002781092634420428958667331583439969508477268971220492053509106626264606299381008306416615257347616898 (-768872743313951103/182187500000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_17 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3660968486192466252880499990883337303423108404264986575174229955530938834405324885990077392141353918509130917512278525514900933905578033652562752910482594921241883920262544902049078494822596727169268602964345694970876686208308679920293716915622144 (-49165361838547338977709/11660000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_18 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3664625371170272888509963935573484346480432129619236773151985417953112618037273915036804220850882794454622032032514191044029552354002563968585999303871331292080848150570330739856240062741560320200768505442478129675221683155356319761698108670710016 (-246072360990576834205291/58300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0300_19 : ReplayLeaf 120 10 := (decodeReplayLeaf 16 3663468835323207362971156285315042997582162501647664472136730261072974078647420911536407393057340070556311091679975564315544557281131804207899278591370325198763069998671182874212062321300679050622393260565865827149841076363441034910101737206001792 (-1229973519024475949960111/291500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0300 : ChartTree 120 10 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band0Box0300_0)
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0300_1)
                (.leaf leaf_relativeHlawka330Band0Box0300_2))
              (.leaf leaf_relativeHlawka330Band0Box0300_3))
            (.split 0 true
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0300_4)
                (.leaf leaf_relativeHlawka330Band0Box0300_5))
              (.leaf leaf_relativeHlawka330Band0Box0300_6))))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band0Box0300_7)
          (.leaf leaf_relativeHlawka330Band0Box0300_8)))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band0Box0300_9)
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0300_10)
            (.leaf leaf_relativeHlawka330Band0Box0300_11)))
        (.leaf leaf_relativeHlawka330Band0Box0300_12)))
    (.split 1 true
      (.split 0 true
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band0Box0300_13)
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0300_14)
            (.leaf leaf_relativeHlawka330Band0Box0300_15)))
        (.leaf leaf_relativeHlawka330Band0Box0300_16))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band0Box0300_17)
          (.leaf leaf_relativeHlawka330Band0Box0300_18))
        (.leaf leaf_relativeHlawka330Band0Box0300_19)))

private def supportIndex_relativeHlawka330Band0Box0300 {n : ℕ} (start : ℕ) (h : start+n≤120)
    (j : Fin n) : Fin 120 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0300_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0300.support (supportIndex_relativeHlawka330Band0Box0300 0 (by decide) j)).witness).Valid supportGridRelative531d160n64 (531/371:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0300_through120 : ∀ j : Fin 56, ((model_relativeHlawka330Band0Box0300.support (supportIndex_relativeHlawka330Band0Box0300 64 (by decide) j)).witness).Valid supportGridRelative531d160n64 (531/371:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0300 : ∀ j, ((model_relativeHlawka330Band0Box0300.support j).witness).Valid supportGridRelative531d160n64 (531/371:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0300 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0300_through64 a
    rwa [hEq] at hValid
  by_cases ht120 : j.val<120
  · let a : Fin 56 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0300 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0300_through120 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0300_0_valid : leaf_relativeHlawka330Band0Box0300_0.Valid model_relativeHlawka330Band0Box0300 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0300_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_1_valid : leaf_relativeHlawka330Band0Box0300_1.Valid model_relativeHlawka330Band0Box0300 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0300_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_2_valid : leaf_relativeHlawka330Band0Box0300_2.Valid model_relativeHlawka330Band0Box0300 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0300_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_3_valid : leaf_relativeHlawka330Band0Box0300_3.Valid model_relativeHlawka330Band0Box0300 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0300_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_4_valid : leaf_relativeHlawka330Band0Box0300_4.Valid model_relativeHlawka330Band0Box0300 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0300_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_5_valid : leaf_relativeHlawka330Band0Box0300_5.Valid model_relativeHlawka330Band0Box0300 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0300_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_6_valid : leaf_relativeHlawka330Band0Box0300_6.Valid model_relativeHlawka330Band0Box0300 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0300_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_7_valid : leaf_relativeHlawka330Band0Box0300_7.Valid model_relativeHlawka330Band0Box0300 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0300_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_8_valid : leaf_relativeHlawka330Band0Box0300_8.Valid model_relativeHlawka330Band0Box0300 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0300_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_9_valid : leaf_relativeHlawka330Band0Box0300_9.Valid model_relativeHlawka330Band0Box0300 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0300_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_10_valid : leaf_relativeHlawka330Band0Box0300_10.Valid model_relativeHlawka330Band0Box0300 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0300_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_11_valid : leaf_relativeHlawka330Band0Box0300_11.Valid model_relativeHlawka330Band0Box0300 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0300_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_12_valid : leaf_relativeHlawka330Band0Box0300_12.Valid model_relativeHlawka330Band0Box0300 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band0Box0300_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_13_valid : leaf_relativeHlawka330Band0Box0300_13.Valid model_relativeHlawka330Band0Box0300 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0300_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_14_valid : leaf_relativeHlawka330Band0Box0300_14.Valid model_relativeHlawka330Band0Box0300 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0300_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_15_valid : leaf_relativeHlawka330Band0Box0300_15.Valid model_relativeHlawka330Band0Box0300 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0300_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_16_valid : leaf_relativeHlawka330Band0Box0300_16.Valid model_relativeHlawka330Band0Box0300 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0300_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_17_valid : leaf_relativeHlawka330Band0Box0300_17.Valid model_relativeHlawka330Band0Box0300 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0300_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_18_valid : leaf_relativeHlawka330Band0Box0300_18.Valid model_relativeHlawka330Band0Box0300 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0300_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0300_19_valid : leaf_relativeHlawka330Band0Box0300_19.Valid model_relativeHlawka330Band0Box0300 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0300) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band0Box0300_19 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0300 : tree_relativeHlawka330Band0Box0300.Valid model_relativeHlawka330Band0Box0300 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0300_0_valid,⟨⟨⟨leaf_relativeHlawka330Band0Box0300_1_valid,leaf_relativeHlawka330Band0Box0300_2_valid⟩,leaf_relativeHlawka330Band0Box0300_3_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0300_4_valid,leaf_relativeHlawka330Band0Box0300_5_valid⟩,leaf_relativeHlawka330Band0Box0300_6_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0300_7_valid,leaf_relativeHlawka330Band0Box0300_8_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0300_9_valid,⟨leaf_relativeHlawka330Band0Box0300_10_valid,leaf_relativeHlawka330Band0Box0300_11_valid⟩⟩,leaf_relativeHlawka330Band0Box0300_12_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0300_13_valid,⟨leaf_relativeHlawka330Band0Box0300_14_valid,leaf_relativeHlawka330Band0Box0300_15_valid⟩⟩,leaf_relativeHlawka330Band0Box0300_16_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0300_17_valid,leaf_relativeHlawka330Band0Box0300_18_valid⟩,leaf_relativeHlawka330Band0Box0300_19_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0300 (p : ℝ) (hpa : (53/16 : ℝ)≤p) (hpb : p≤(531/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (70169279/58300000 : ℝ) (258358449/116600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0300.orders model_relativeHlawka330Band0Box0300.signs := by
    simpa only [model_relativeHlawka330Band0Box0300,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0300.orders model_relativeHlawka330Band0Box0300.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0300.orders model_relativeHlawka330Band0Box0300.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0300.caps j).Valid (53/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0300_0_valid
    · exact cap_relativeHlawka330Band0Box0300_1_valid
    · exact cap_relativeHlawka330Band0Box0300_2_valid
    · exact cap_relativeHlawka330Band0Box0300_3_valid
    · exact cap_relativeHlawka330Band0Box0300_4_valid
    · exact cap_relativeHlawka330Band0Box0300_5_valid
    · exact cap_relativeHlawka330Band0Box0300_6_valid
    · exact cap_relativeHlawka330Band0Box0300_7_valid
    · exact cap_relativeHlawka330Band0Box0300_8_valid
    · exact cap_relativeHlawka330Band0Box0300_9_valid
  have hExtra : model_relativeHlawka330Band0Box0300.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0300.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0300,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0300.signs i (model_relativeHlawka330Band0Box0300.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0300 p (53/16 : ℝ) (531/160:ℚ) (531/371:ℚ) supportGridRelative531d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative531d160n64,support_relativeHlawka330Band0Box0300,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0300 valid_relativeHlawka330Band0Box0300
private def cap_relativeHlawka330Band0Box0301_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(304783/25000000:ℚ),(304783/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0301_8_valid : cap_relativeHlawka330Band0Box0301_8.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0301_8) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0301 : ChartReplay 64 91 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative531d160n64 (by decide) (531/371:ℚ) 4219991857185902531568889876607462653820415727353866713195010952078404056848227707152821135279384075357003293394923184127555791791754897397381186715675791624964234141238514982608667676199711348448892213024145253628973431082922589631027605296716673509579584071485052239170629243269951138644719013777645805740889913536989470189329376810134288493678618493715512733892771386865276892556392935868614586227755949841881665367865436181223343402324788978028740738366575023923598679122066264428325593858352586465002677651053139856494382251057000692627391568223858350435954432143680253298178998845545284111264637124715716009963794595919818160146017785370508843711247069678297843182261585677956860202148458666171266050915896474255570846498179616572727398406867524007615032082834882505955853008980233727787293639229363974315076978007137503044423009673054502355702268168325706940357323682147440901861666256316664511605879761414449666767330306669955067282764656376191742647844663478828871058393000326721826866156081917087272858578960576585971281037228734771013419169956956736390350128382580484222850216818612374004502869425022791083450973213656358269089696254685853457376027241152682197927775913840400033789056936296326839045516456132110372077801698645331621244065668309382470925814562969544577991748005225550032868761626017378715144888345407536850581641360732912283661433424877848096922543821322803294389470938164507188807823625336411582469262139683253733981686001929540652195395502302259509963691782042492293682896793974230215915481350388821899712099947828759096116565936021298979127017355371378984484561224592494332077912628658124179475115235865520632797051283863357319439863127302862019978174323331434590415090770397540759684523860556031572162427046182556943010362206888704797319142085943939677461829642986703599553306046038684770009941923758426452170687301874890740673042576516934825881000222488340508370894871287765306578241401233468281102521937015594941622132003544010726917097402923081607263984995640601603385408336307855684006683545771502068548784184521070209332608274918047424445585952322385817966717974635914851219366134809709130524137283246499468722248150937121974874682422185702986332219642616373794718353821604557767814312718990063198261798701043093231624641247846631671633909658280074438207194896046176260383830556484927385269320521153097760925756546728264 j.val
  caps := ![cap_relativeHlawka330Band0Box0300_1,cap_relativeHlawka330Band0Box0300_2,cap_relativeHlawka330Band0Box0300_6,cap_relativeHlawka330Band0Box0300_5,cap_relativeHlawka330Band0Box0300_9,cap_relativeHlawka330Band0Box0300_0,cap_relativeHlawka330Band0Box0300_8,cap_relativeHlawka330Band0Box0300_7,cap_relativeHlawka330Band0Box0301_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0301_0 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3664998389274543540981007112679706576730439898668325206692016869069509582550814578376379759210689151175386100620634878594006601262697368232363703659233966772609916321531972434812302825452793450495096011439436498081449337119341954200386173236265091 (-1230487040966616872647611/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0301_1 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3664935459888333140646233674129984163692661043403931596123004309874369503606206613704708012976802671314774141628898218711032162880167273174760091285065904338391586670656403435063312136455865508809962062870241748176119469112626636012556715539243139 (-1230465912366247183814997/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0301_2 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3665034073570532210156384358595308075359412358204365836609611083251921015882047126975147988263954614635729637090253071862499593605939904686394667383770246212913206854555877086331588893649388805076757893301467995946219343788064324622210411406962819 (-49219960861906503157209/11660000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0301_3 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3665030296765481968272045344678666367213443583128778154576808574133903534709764630281075837953404920209423540931162530327856543230770790011542786500303510005290270929430662817241226609655896333709754506624898554254840450248564664401016799468355715 (-1538122202338875357/364375000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0301_4 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3664873311910064662992685984777900394350275426791232342335680706308885947668210878107761888256029042972205703830259729909600995693424207652080794210599114794117769848496608483258389361591754133780781018084923748846772208996975413668760191975219329 (-615222520391378046566307/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0301_5 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3665003155862985749237094577294716172489295162889067101550217258664026280485941397938873048255931543779192605593967975708518443340474044336295397279611588006947129913926247081529503232997086175031825971645904258267526781668596078134525096973070465 (-1230488649892602381247611/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0301_6 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3665205670754453464735770222842760931651329740048545535390846099809608521997823030222867071273996139660973614419849597003371692492189436905259123793382662390690863108145126722318472245653521440073673636837384079359603563576413348577397174836629764 (-246111327517435858035291/58300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0301_7 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3663468652994688480743513749328782587118402735308123757993857303247912388842657118999615024859928521121856701746147762712717876925819187355425609569501710689526239793751766797870063163783595518094154699207233302127490131395873568454881758262038788 (-245994688430008135725291/58300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0301_8 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3663619725196682843690935740725844672103255214990903727022670002033115154904850528089346772461726143564776483793830468424565391648623643776896846841975451132197288639035392383734283941622612500999255504179797752947070069196165766341728721292202244 (-1230024188728727261085003/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0301_9 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3664648631079994463747783214896334417397525149967489076234612678942691387599648677874107967567978380609002794611999394932426700576518910602948760538717157710928938595294595647525603704877564018096544804762338127586697179994778734081982553320841345 (-98429570206963799649/23320000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0301_10 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3665094346169741508413470406937734924203975908305060944428529152440317210447534965091360445788118245464175901590556707365811108196883722408399496197650109116309598371977643957827563242995662369385544759206629573396687976889680685281840367562625287 (-1230519265115948517247611/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0301_11 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3665009823877419149776961495327985014430915882240383243474876862500802951974687105397492420878938743673113059430423073445801920091178256659899703762474519881404682069583619514756189733374568467931549545802619131773600853174252319408345912287924488 (-4921963588300544187/1166000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0301 : ChartTree 91 9 :=
  .split 2 true
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0301_0)
            (.leaf leaf_relativeHlawka330Band0Box0301_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0301_2)
            (.leaf leaf_relativeHlawka330Band0Box0301_3)))
        (.split 0 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0301_4)
            (.leaf leaf_relativeHlawka330Band0Box0301_5))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0301_6)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0301_7)
              (.leaf leaf_relativeHlawka330Band0Box0301_8)))))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band0Box0301_9)
        (.leaf leaf_relativeHlawka330Band0Box0301_10)))
    (.leaf leaf_relativeHlawka330Band0Box0301_11)

private def supportIndex_relativeHlawka330Band0Box0301 {n : ℕ} (start : ℕ) (h : start+n≤91)
    (j : Fin n) : Fin 91 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0301_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0301.support (supportIndex_relativeHlawka330Band0Box0301 0 (by decide) j)).witness).Valid supportGridRelative531d160n64 (531/371:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0301_through91 : ∀ j : Fin 27, ((model_relativeHlawka330Band0Box0301.support (supportIndex_relativeHlawka330Band0Box0301 64 (by decide) j)).witness).Valid supportGridRelative531d160n64 (531/371:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0301 : ∀ j, ((model_relativeHlawka330Band0Box0301.support j).witness).Valid supportGridRelative531d160n64 (531/371:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0301 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0301_through64 a
    rwa [hEq] at hValid
  by_cases ht91 : j.val<91
  · let a : Fin 27 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0301 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0301_through91 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0301_0_valid : leaf_relativeHlawka330Band0Box0301_0.Valid model_relativeHlawka330Band0Box0301 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0301) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0301_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0301_1_valid : leaf_relativeHlawka330Band0Box0301_1.Valid model_relativeHlawka330Band0Box0301 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0301) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0301_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0301_2_valid : leaf_relativeHlawka330Band0Box0301_2.Valid model_relativeHlawka330Band0Box0301 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0301) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0301_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0301_3_valid : leaf_relativeHlawka330Band0Box0301_3.Valid model_relativeHlawka330Band0Box0301 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0301) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0301_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0301_4_valid : leaf_relativeHlawka330Band0Box0301_4.Valid model_relativeHlawka330Band0Box0301 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0301) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0301_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0301_5_valid : leaf_relativeHlawka330Band0Box0301_5.Valid model_relativeHlawka330Band0Box0301 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0301) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0301_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0301_6_valid : leaf_relativeHlawka330Band0Box0301_6.Valid model_relativeHlawka330Band0Box0301 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0301) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0301_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0301_7_valid : leaf_relativeHlawka330Band0Box0301_7.Valid model_relativeHlawka330Band0Box0301 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0301) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0301_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0301_8_valid : leaf_relativeHlawka330Band0Box0301_8.Valid model_relativeHlawka330Band0Box0301 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0301) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0301_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0301_9_valid : leaf_relativeHlawka330Band0Box0301_9.Valid model_relativeHlawka330Band0Box0301 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0301) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band0Box0301_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0301_10_valid : leaf_relativeHlawka330Band0Box0301_10.Valid model_relativeHlawka330Band0Box0301 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0301) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band0Box0301_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0301_11_valid : leaf_relativeHlawka330Band0Box0301_11.Valid model_relativeHlawka330Band0Box0301 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0301) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band0Box0301_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0301 : tree_relativeHlawka330Band0Box0301.Valid model_relativeHlawka330Band0Box0301 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0301_0_valid,leaf_relativeHlawka330Band0Box0301_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0301_2_valid,leaf_relativeHlawka330Band0Box0301_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0301_4_valid,leaf_relativeHlawka330Band0Box0301_5_valid⟩,⟨leaf_relativeHlawka330Band0Box0301_6_valid,⟨leaf_relativeHlawka330Band0Box0301_7_valid,leaf_relativeHlawka330Band0Box0301_8_valid⟩⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0301_9_valid,leaf_relativeHlawka330Band0Box0301_10_valid⟩⟩,leaf_relativeHlawka330Band0Box0301_11_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0301 (p : ℝ) (hpa : (53/16 : ℝ)≤p) (hpb : p≤(531/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (70169279/58300000 : ℝ) (258358449/116600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0301.orders model_relativeHlawka330Band0Box0301.signs := by
    simpa only [model_relativeHlawka330Band0Box0301,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0301.orders model_relativeHlawka330Band0Box0301.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0301.orders model_relativeHlawka330Band0Box0301.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0301.caps j).Valid (53/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0300_1_valid
    · exact cap_relativeHlawka330Band0Box0300_2_valid
    · exact cap_relativeHlawka330Band0Box0300_6_valid
    · exact cap_relativeHlawka330Band0Box0300_5_valid
    · exact cap_relativeHlawka330Band0Box0300_9_valid
    · exact cap_relativeHlawka330Band0Box0300_0_valid
    · exact cap_relativeHlawka330Band0Box0300_8_valid
    · exact cap_relativeHlawka330Band0Box0300_7_valid
    · exact cap_relativeHlawka330Band0Box0301_8_valid
  have hExtra : model_relativeHlawka330Band0Box0301.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0301.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0301,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0301.signs i (model_relativeHlawka330Band0Box0301.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0301 p (53/16 : ℝ) (531/160:ℚ) (531/371:ℚ) supportGridRelative531d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative531d160n64,support_relativeHlawka330Band0Box0301,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0301 valid_relativeHlawka330Band0Box0301
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (53/16 : ℝ)≤p) (hb : p≤(531/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (70169279/58300000 : ℝ) (258358449/116600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0300 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0301 p ha hb X h he ht

#print axioms solution
