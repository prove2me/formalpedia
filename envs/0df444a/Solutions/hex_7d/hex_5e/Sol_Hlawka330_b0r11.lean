-- Prove2me | solution 1 for Hlawka330.b0r11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:54:52.19814+00:00
-- url     : https://prove2.me/submissions/e5a0b346-69d8-4614-8776-5c75b491cc1c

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

def gridExponentsRelative53d16n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224571486363, 10224571486366), (10450642030698, 10450642030701), (10678198698519, 10678198698522),
  (10907228858977, 10907228858980), (11137720173358, 11137720173361), (11369660584175, 11369660584178), (11603038304822, 11603038304825),
  (11837841809744, 11837841809747), (12074059825099, 12074059825102), (12311681319877, 12311681319880), (12550695497451, 12550695497454),
  (12791091787525, 12791091787528), (13032859838468, 13032859838471), (13275989510000, 13275989510003), (13520470866213, 13520470866216),
  (13766294168913, 13766294168916), (14013449871254, 14013449871257), (14261928611658, 14261928611661), (14511721207994, 14511721207997),
  (14762818652018, 14762818652021), (15015212104035, 15015212104038), (15268892887804, 15268892887807), (15523852485636, 15523852485639),
  (15780082533711, 15780082533714), (16037574817571, 16037574817574), (16296321267801, 16296321267804), (16556313955884, 16556313955887),
  (16817545090215, 16817545090218), (17080007012265, 17080007012268), (17343692192907, 17343692192910), (17608593228866, 17608593228869),
  (17874702839314, 17874702839317), (18142013862583, 18142013862586), (18410519253008, 18410519253011), (18680212077880, 18680212077883),
  (18951085514506, 18951085514509), (19223132847383, 19223132847386), (19496347465463, 19496347465466), (19770722859520, 19770722859523),
  (20046252619609, 20046252619612), (20322930432601, 20322930432604), (20600750079821, 20600750079824), (20879705434747, 20879705434750),
  (21159790460800, 21159790460803), (21440999209197, 21440999209200), (21723325816882, 21723325816885), (22006764504516, 22006764504519),
  (22291309574545, 22291309574548), (22576955409311, 22576955409314), (22863696469243, 22863696469246), (23151527291088, 23151527291091),
  (23440442486204, 23440442486207), (23730436738912, 23730436738915), (24021504804884, 24021504804887), (24313641509590, 24313641509593),
  (24606841746792, 24606841746795), (24901100477077, 24901100477080), (25196412726437, 25196412726440), (25492773584892, 25492773584895),
  (25790178205146, 25790178205149), (26088621801294, 26088621801297), (26388099647552, 26388099647555), (26688607077034, 26688607077037),
  (26990139480557, 26990139480560)
]

def supportGridRelative53d16n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative53d16n64[i.val]!⟩

theorem supportGridValidRelative53d16n64 : supportGridRelative53d16n64.Valid (53/37:ℚ) (53/37:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0110_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0110_0_valid : cap_relativeHlawka330Band0Box0110_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0110_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0110_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(126821/50000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0110_1_valid : cap_relativeHlawka330Band0Box0110_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0110_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0110_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0110_2_valid : cap_relativeHlawka330Band0Box0110_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0110_2) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0110_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(253457/100000000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0110_3_valid : cap_relativeHlawka330Band0Box0110_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0110_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0110_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0110_4_valid : cap_relativeHlawka330Band0Box0110_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0110_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0110_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(2236501/100000000:ℚ),(155521/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0110_5_valid : cap_relativeHlawka330Band0Box0110_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0110_5) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0110_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4975233367139/5000000000000:ℚ),(1746/78125:ℚ),(1746/78125:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0110_6_valid : cap_relativeHlawka330Band0Box0110_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0110_6) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0110_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0110_7_valid : cap_relativeHlawka330Band0Box0110_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0110_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0110_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0110_8_valid : cap_relativeHlawka330Band0Box0110_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0110_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0110 : ChartReplay 64 65 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative53d16n64 (by decide) (53/37:ℚ) 157078848044489406493043529326148016360000963082871844409462258162131764567583856613538096804818888098215978113101566204545256276487904080790065595405871141556609555340337408953931588991215513538127722469571216743281979592437981204934457195795382026140488507418421666916268418941327122597730765446572603421827502921748963040349786321111292746300960340423364991899500063488174921563903839110122851761898679408157345875248387676323749977334319381213008728060140810723453928979318195523865390792121517002444757840091450897410741367126156385045202403723763272461930566693707726028940117944944061433993142439684562820694837711543371164717907788424788973284506240268424225745403283189112827024392718544197765786511225828966720127870861079374763017497601669918214223451113435402481717799626020697523025897791020947217842182228176416777123166477416832679346493567692781214910270177013101096203575988845942463630439363933835434505364800030555952426692833570670564067369610405025699076133452534185107215125219192563933486688684787913260333467869656061058271277486527605230955746576272321557406976443955599589510904604857111738937628648717997528184737343024568885438028315920082772931140661698957571409865027619353639641494934073854591870853357667991613101431488934847853707630971115539955865799588509581997090734514000446427356528639627948040361426014735325506367394171659325606573289755278378561295174638102609347566934411949960219025415415244938598486824169645719411909864360673890325895511506427411355891093078307046888249127632239159157580050831781518658130730065421571275119862335857198244394494835552203374092243854439312870995916636724281728308074909839273790224453219676418847678507395 j.val
  caps := ![cap_relativeHlawka330Band0Box0110_0,cap_relativeHlawka330Band0Box0110_1,cap_relativeHlawka330Band0Box0110_2,cap_relativeHlawka330Band0Box0110_3,cap_relativeHlawka330Band0Box0110_4,cap_relativeHlawka330Band0Box0110_5,cap_relativeHlawka330Band0Box0110_6,cap_relativeHlawka330Band0Box0110_7,cap_relativeHlawka330Band0Box0110_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0110_0 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3640599629572939839310559758363440248069898910666048695671466371385573699778620788760318599925035143194596416484886548066931702400883147556281115297976154624241924782278249336953286573575061519705933657307704679732782781092704137338219603879518337 (-2096561605781637129/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0110_1 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3641232830474750208577167947548892050856478818959344049648915961130634043848510094494739902012383671365610528352104276551779259092130870762427178225657531081730282882256612454582347296141056492030485685967868232555466973659967724335719551636504834 (-2096926249251887139/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0110_2 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3640386904284372333596224281597523101337509094883465449121691675720572373293425254994254650208165875385333792942842698686133212369030137434050432079748616588174953209572236965223239185521822664894089506137739343906219686148353947196641842028511490 (-2096439064410897369/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0110_3 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3636931231851464160957142768492137438617290768672056458150554314825958779855037073665064250548694888653713451240615342553574211535524915856623876502568930313952801434323203033132745178316749274834136101120308241034350383437333371576554043434299523 (-16362882819330411/3906250000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0110_4 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3639463722895526589403633165102882162719162243683556814807210935369568822298649055980465598265936278106411374131133417024191346741897038035783537989235466515389733531285933422121143911832603081845100649957658895195550541469192637577796331504476289 (-2095907428739881239/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0110_5 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3641226839680533123208702470550069552985412221812337808468397412742742461498675198818901088140605412826350614192381855470784530494562145734928703347682026631880688199214774387241364421011737649582447096867453356369010409611395545225456946962923778 (-65528836758377553/15625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0110_6 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3633988449544328426064367160639174577455626649411321597540711812862517388656440848731205325883202514186620248004891016363308664168449336703420597430778493934035293037302126252901494650617193635263669195637256794029641913288266170145845007411462275 (-418550869737222903/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0110_7 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3636962071418216205806191388801315753646501086152449316996862066865529024449452029085910181944178806772198105848414535876595307022713496682664667268850910813873448790359838024643283976691100373681153407265023431840825525797570782850786464237011075 (-209446682035230111/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0110_8 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3639528657895452723734352319772030262354958117897839111898411620276802845153932727799245394328661717211077206018752765759931495512498791155686614256458554918584203624375506113598019346774701322048879489845659658655299871234166036091613721769238657 (-2095944824354328531/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0110_9 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3641338476828420906591325202468482365038620289773071001450168934878393986700822060551968728558992662825409024046047427955479771626188405850809029768040749316363787564370713010860860814971794476778871953622257107768032484605393158836528424073003138 (-10484935569051669/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0110_10 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3639194632047456265629513552389593650605848909474728002985132304556168023433642463921604393968970372242308888195751235419974207797284883666738868159608722738491314403627194307531059299084818525362594532723722014647741072978391889109875048263884929 (-2095752458780680011/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0110_11 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3640993615456970286468027832651210073532722365325759726107931630048630384198628774583872338901766973862394319038034946035018576179653634097776883820024877287706147171450429468640135368087510476519588077751944993709366437400082883698855131513454722 (-1048394240952775629/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0110_12 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3639343672588803232615148349968116879881667613291143367536694226341490658341003374784571937528778013298848181520561436946926015770231193772177738607889642090538521162713500733531811650047124211332712513687643104476297031226612982115866267193868551 (-523959571366740771/125000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0110 : ChartTree 65 9 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band0Box0110_0)
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band0Box0110_1)
            (.leaf leaf_relativeHlawka330Band0Box0110_2)))
        (.leaf leaf_relativeHlawka330Band0Box0110_3))
      (.split 2 false
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band0Box0110_4)
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0110_5)
            (.leaf leaf_relativeHlawka330Band0Box0110_6)))
        (.leaf leaf_relativeHlawka330Band0Box0110_7)))
    (.split 2 false
      (.split 1 false
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band0Box0110_8)
          (.leaf leaf_relativeHlawka330Band0Box0110_9))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band0Box0110_10)
          (.leaf leaf_relativeHlawka330Band0Box0110_11)))
      (.leaf leaf_relativeHlawka330Band0Box0110_12))

private def supportIndex_relativeHlawka330Band0Box0110 {n : ℕ} (start : ℕ) (h : start+n≤65)
    (j : Fin n) : Fin 65 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0110_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0110.support (supportIndex_relativeHlawka330Band0Box0110 0 (by decide) j)).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0110_through65 : ∀ j : Fin 1, ((model_relativeHlawka330Band0Box0110.support (supportIndex_relativeHlawka330Band0Box0110 64 (by decide) j)).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0110 : ∀ j, ((model_relativeHlawka330Band0Box0110.support j).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0110 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0110_through64 a
    rwa [hEq] at hValid
  by_cases ht65 : j.val<65
  · let a : Fin 1 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0110 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0110_through65 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0110_0_valid : leaf_relativeHlawka330Band0Box0110_0.Valid model_relativeHlawka330Band0Box0110 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0110) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0110_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0110_1_valid : leaf_relativeHlawka330Band0Box0110_1.Valid model_relativeHlawka330Band0Box0110 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0110) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band0Box0110_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0110_2_valid : leaf_relativeHlawka330Band0Box0110_2.Valid model_relativeHlawka330Band0Box0110 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0110) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0110_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0110_3_valid : leaf_relativeHlawka330Band0Box0110_3.Valid model_relativeHlawka330Band0Box0110 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0110) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0110_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0110_4_valid : leaf_relativeHlawka330Band0Box0110_4.Valid model_relativeHlawka330Band0Box0110 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0110) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0110_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0110_5_valid : leaf_relativeHlawka330Band0Box0110_5.Valid model_relativeHlawka330Band0Box0110 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0110) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band0Box0110_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0110_6_valid : leaf_relativeHlawka330Band0Box0110_6.Valid model_relativeHlawka330Band0Box0110 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0110) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band0Box0110_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0110_7_valid : leaf_relativeHlawka330Band0Box0110_7.Valid model_relativeHlawka330Band0Box0110 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0110) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0110_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0110_8_valid : leaf_relativeHlawka330Band0Box0110_8.Valid model_relativeHlawka330Band0Box0110 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0110) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0110_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0110_9_valid : leaf_relativeHlawka330Band0Box0110_9.Valid model_relativeHlawka330Band0Box0110 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0110) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0110_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0110_10_valid : leaf_relativeHlawka330Band0Box0110_10.Valid model_relativeHlawka330Band0Box0110 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0110) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0110_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0110_11_valid : leaf_relativeHlawka330Band0Box0110_11.Valid model_relativeHlawka330Band0Box0110 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0110) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0110_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0110_12_valid : leaf_relativeHlawka330Band0Box0110_12.Valid model_relativeHlawka330Band0Box0110 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0110) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0110_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0110 : tree_relativeHlawka330Band0Box0110.Valid model_relativeHlawka330Band0Box0110 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0110_0_valid,⟨leaf_relativeHlawka330Band0Box0110_1_valid,leaf_relativeHlawka330Band0Box0110_2_valid⟩⟩,leaf_relativeHlawka330Band0Box0110_3_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0110_4_valid,⟨leaf_relativeHlawka330Band0Box0110_5_valid,leaf_relativeHlawka330Band0Box0110_6_valid⟩⟩,leaf_relativeHlawka330Band0Box0110_7_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0110_8_valid,leaf_relativeHlawka330Band0Box0110_9_valid⟩,⟨leaf_relativeHlawka330Band0Box0110_10_valid,leaf_relativeHlawka330Band0Box0110_11_valid⟩⟩,leaf_relativeHlawka330Band0Box0110_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0110 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(53/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0110.orders model_relativeHlawka330Band0Box0110.signs := by
    simpa only [model_relativeHlawka330Band0Box0110,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0110.orders model_relativeHlawka330Band0Box0110.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0110.orders model_relativeHlawka330Band0Box0110.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0110.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0110_0_valid
    · exact cap_relativeHlawka330Band0Box0110_1_valid
    · exact cap_relativeHlawka330Band0Box0110_2_valid
    · exact cap_relativeHlawka330Band0Box0110_3_valid
    · exact cap_relativeHlawka330Band0Box0110_4_valid
    · exact cap_relativeHlawka330Band0Box0110_5_valid
    · exact cap_relativeHlawka330Band0Box0110_6_valid
    · exact cap_relativeHlawka330Band0Box0110_7_valid
    · exact cap_relativeHlawka330Band0Box0110_8_valid
  have hExtra : model_relativeHlawka330Band0Box0110.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0110.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0110,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0110.signs i (model_relativeHlawka330Band0Box0110.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0110 p (33/10 : ℝ) (53/16:ℚ) (53/37:ℚ) supportGridRelative53d16n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative53d16n64,support_relativeHlawka330Band0Box0110,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0110 valid_relativeHlawka330Band0Box0110
private def model_relativeHlawka330Band0Box0111 : ChartReplay 64 97 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative53d16n64 (by decide) (53/37:ℚ) 411011522865462992257712747859979397987617093366214398188749807997532188553976298060875199940335142764500693091225883265441241779097893407084734046403534729261128322047712058610188335379301578754309422208987109814762520921942939777200073114392505885771389806599975465540978128359113917206911199723112087194788612334130656338493373560169961464243182782345671358256670134667394541887073750382170783628534233248262543454123963868964081162031361443104043132238089273089157900496796146364550740771653977388202241576215141654861711528196927528485644956361872678176190163728013816113309702111721252398455370751945073497268963350004825552441485492729979106824482462701019853672563635943647093723812277932256955609525805971186432523519795883146036833827192679138559530013143181406071929470882928848177214064313523394080877157743316993427436504395427282300017209138016715286410302586139737994033898221503367182551677377752492892049005430322333530961239309775625157930874038652548636837056266591509960885997503613568271197315429593455116628236284636798528115718004687968310674145725335304975427837306257387514584040777958905143772707924706817481216691445006635368348160805445213366604035399404894005846957883103347149328917078662053863776170079169757716549657229232370463333837687393241189249381107330396606278124121590524393770383586866664601067278029032250882402495350163619845286143450820351166394015262038706089515890857360483244258803538845119053362168906779941537948094183556505659659013567668453299103028308136148422668528386521362512855724710332672914637024697018392772017205478987322293898261270314829881214764885595218361485330870073965589488627715146917732461111579146211532784316957283278673669906213737634969442860757661178437041257562836359269761044868967463842060341913304529917102802966689106058400240248735995365222856406089008311767838050448305534543390775176584892417533528332575907088567937953484241588771590065570847079521787910211884455976215181406290199148921370074503298576980997373147900402506238297426516362772790287912057030415212684219651722434653711948566024435159803779513974319929917739484097805772517149303041310949118755750523804754907750371986312293533804752143154618978395113498446052129569457566976314704073127551362647903559507964261778445279523640067443544603987547994365911548911505622717677439206228690053373181086708726432577570752562955990916800444389603887057535280845493531649658727010921917166663058893968731881759494348529124478300416694834316812278118993206131050461295423149 j.val
  caps := ![cap_relativeHlawka330Band0Box0110_0,cap_relativeHlawka330Band0Box0110_3,cap_relativeHlawka330Band0Box0110_2,cap_relativeHlawka330Band0Box0110_4,cap_relativeHlawka330Band0Box0110_1,cap_relativeHlawka330Band0Box0110_5,cap_relativeHlawka330Band0Box0110_6,cap_relativeHlawka330Band0Box0110_7,cap_relativeHlawka330Band0Box0110_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0111_0 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3641153882225741811358395852192194560467326909034051975582785474009473104634841012676782579937119664799628659941487470779229926080761781237673231379316382221159584018050214014099199386173282734938246997174499609973433355604341017598849063346929920 (-1048440383647141489/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0111_1 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3641147474680623097273189631444456722618502680157789472137610046341919933371295893268477627268261568658222716200284904926235321507890843221408157581732367493631318351046430426065046362335930016244738949677515088005970528201653399082914984398848256 (-1048438535586211573/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0111_2 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3640431574771686857308942530705618118146189087333927474203662505096708308952158176315159580421440701424522735849884773935344755004399637446449856985590346534137360491569324376329684545957690675829773505253031302053828436566760637307534877416329344 (-20964648293424831/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0111_3 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3640431262208509798413587731968828042349627401090554321659156157615923384243059809932370944351690230156908043968383695920892890373249813755109243989518490733881945005336789543688479626328513763011429497678860083604852126437690544586936801186029696 (-524116154869234699/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0111_4 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3641357855745366105548030784714172229404647262444251047611044902885899846636820055213728434818993512861239695198841501586110453250773086819246192872095992552329493026391088631335029468424887725114390229582777840838030580886092743743848560795484419 (-2096998265140807869/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0111_5 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3641831988037248278284623050538789655279548457542497503144611565474814753841144171330388064119039293573189926302523240313900263228979151060438072082311483339799363395823226216304546874100969093750529541077918958911671718781741648583213654831431936 (-131079453439028937/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0111_6 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3641164795889989555786550030564264298610800143184071981793562482517774743396935869610450693103278636757130541024897011112353717619520703693513580364582268694124421292333400380134679909787413598655050886693858674030047684318107516114819765285408896 (-419377411191805407/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0111_7 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3641203605817742937357034194752476053120911302294492638780017969831329963343834431546085381723626468302462417212795402334275996932505387833767657963084834551771129099956899217388400785889823686127085448284445385449617414601539702372121074106269952 (-41938187775939207/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0111_8 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3640537559735465375481849197185384322389310369177596710691863546003550097631669318448421931418977488241924932240575646456431634169332996517726500929086008648560365759398493133444148705092305018469084373885523785915626171949314944052591985542901888 (-1048262911025356877/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0111_9 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3639717185584770467450413208617847207310856327283557167682071729970462631120939010497541891077146458695936066790493036797641004581794782011944982071484234899649547141903651432571227542886761048035967171255669538692245086438743564746849860756603139 (-209605337858893323/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0111_10 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3641496685889613701744305195800722337367481527501048470245208769450258039111548173560355576533533381936407172535227135477541768232496551161810784726721960417401283413949722178140066936672660098434044441788342288358496361926878947378822390822895872 (-1048539077515478871/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0111_11 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3641128278092196558461242643370176504261265316482851908540227616215296404579336746679085552044891258992446442846742570763326557161585084876272424752243232256347768620535167272876784826049376079432598066048303463852987769582795431431875469343097090 (-419373207813664387/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0111_12 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3640995777352274930554999906122544373016925049944901984605208349595148028241614617063478362305680673146969855553131159309600175477758591613828937949428375437090705050387105553042257583916836376215682788599631064076346003338661650147157380966809859 (-20967896956578567/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0111_13 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3641814015654597229255916588863759574688574097344910452816471576464405959675777105042665274267213379364479064436239770060940305471749651630840934157076608164839579001022192317148732208906866018836532043720188783483571801933742168503766681982763267 (-2097260908048189157/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0111_14 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3641330272045036808001053395644208638716136749621956260653171953276281175363936002823100079070101779966618044823399279116427919746122113965770245826781644928412464961262924076216498143383505861236451596554261925982142203309041074659296964123984128 (-1048491168300495309/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0111_15 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3641050319626581284310041894256495560032595778358960547754769515144322096444503892702129698496193967807987084672854058344833770403531911428390691493769126598826730405926191793309136084293762917516173131860618634510528853480695625565209966892187906 (-1048410555953808179/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0111_16 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3639261051722471279817694956641507633401055835609747202788671126382626509351524747187589391973345279746405464296591691519653828060414460507945926065066333974383395091263196928721758215296177909464062533807012661975473017039772490062654619808366722 (-1047895367326475921/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0111 : ChartTree 97 9 :=
  .split 0 true
    (.split 2 false
      (.split 1 false
        (.split 1 true
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band0Box0111_0)
              (.leaf leaf_relativeHlawka330Band0Box0111_1))
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band0Box0111_2)
              (.leaf leaf_relativeHlawka330Band0Box0111_3)))
          (.leaf leaf_relativeHlawka330Band0Box0111_4))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band0Box0111_5)
          (.leaf leaf_relativeHlawka330Band0Box0111_6)))
      (.split 1 false
        (.split 2 true
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0111_7)
              (.leaf leaf_relativeHlawka330Band0Box0111_8))
            (.leaf leaf_relativeHlawka330Band0Box0111_9))
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0111_10)
              (.leaf leaf_relativeHlawka330Band0Box0111_11))
            (.leaf leaf_relativeHlawka330Band0Box0111_12)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band0Box0111_13)
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0111_14)
            (.leaf leaf_relativeHlawka330Band0Box0111_15)))))
    (.leaf leaf_relativeHlawka330Band0Box0111_16)

private def supportIndex_relativeHlawka330Band0Box0111 {n : ℕ} (start : ℕ) (h : start+n≤97)
    (j : Fin n) : Fin 97 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0111_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0111.support (supportIndex_relativeHlawka330Band0Box0111 0 (by decide) j)).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0111_through97 : ∀ j : Fin 33, ((model_relativeHlawka330Band0Box0111.support (supportIndex_relativeHlawka330Band0Box0111 64 (by decide) j)).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0111 : ∀ j, ((model_relativeHlawka330Band0Box0111.support j).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0111 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0111_through64 a
    rwa [hEq] at hValid
  by_cases ht97 : j.val<97
  · let a : Fin 33 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0111 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0111_through97 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0111_0_valid : leaf_relativeHlawka330Band0Box0111_0.Valid model_relativeHlawka330Band0Box0111 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0111_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0111_1_valid : leaf_relativeHlawka330Band0Box0111_1.Valid model_relativeHlawka330Band0Box0111 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0111_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0111_2_valid : leaf_relativeHlawka330Band0Box0111_2.Valid model_relativeHlawka330Band0Box0111 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band0Box0111_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0111_3_valid : leaf_relativeHlawka330Band0Box0111_3.Valid model_relativeHlawka330Band0Box0111 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band0Box0111_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0111_4_valid : leaf_relativeHlawka330Band0Box0111_4.Valid model_relativeHlawka330Band0Box0111 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0111_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0111_5_valid : leaf_relativeHlawka330Band0Box0111_5.Valid model_relativeHlawka330Band0Box0111 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0111_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0111_6_valid : leaf_relativeHlawka330Band0Box0111_6.Valid model_relativeHlawka330Band0Box0111 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0111_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0111_7_valid : leaf_relativeHlawka330Band0Box0111_7.Valid model_relativeHlawka330Band0Box0111 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0111_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0111_8_valid : leaf_relativeHlawka330Band0Box0111_8.Valid model_relativeHlawka330Band0Box0111 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0111_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0111_9_valid : leaf_relativeHlawka330Band0Box0111_9.Valid model_relativeHlawka330Band0Box0111 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0111_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0111_10_valid : leaf_relativeHlawka330Band0Box0111_10.Valid model_relativeHlawka330Band0Box0111 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0111_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0111_11_valid : leaf_relativeHlawka330Band0Box0111_11.Valid model_relativeHlawka330Band0Box0111 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0111_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0111_12_valid : leaf_relativeHlawka330Band0Box0111_12.Valid model_relativeHlawka330Band0Box0111 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band0Box0111_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0111_13_valid : leaf_relativeHlawka330Band0Box0111_13.Valid model_relativeHlawka330Band0Box0111 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band0Box0111_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0111_14_valid : leaf_relativeHlawka330Band0Box0111_14.Valid model_relativeHlawka330Band0Box0111 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band0Box0111_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0111_15_valid : leaf_relativeHlawka330Band0Box0111_15.Valid model_relativeHlawka330Band0Box0111 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band0Box0111_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0111_16_valid : leaf_relativeHlawka330Band0Box0111_16.Valid model_relativeHlawka330Band0Box0111 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0111) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 true true) leaf_relativeHlawka330Band0Box0111_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0111 : tree_relativeHlawka330Band0Box0111.Valid model_relativeHlawka330Band0Box0111 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0111_0_valid,leaf_relativeHlawka330Band0Box0111_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0111_2_valid,leaf_relativeHlawka330Band0Box0111_3_valid⟩⟩,leaf_relativeHlawka330Band0Box0111_4_valid⟩,⟨leaf_relativeHlawka330Band0Box0111_5_valid,leaf_relativeHlawka330Band0Box0111_6_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0111_7_valid,leaf_relativeHlawka330Band0Box0111_8_valid⟩,leaf_relativeHlawka330Band0Box0111_9_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0111_10_valid,leaf_relativeHlawka330Band0Box0111_11_valid⟩,leaf_relativeHlawka330Band0Box0111_12_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0111_13_valid,⟨leaf_relativeHlawka330Band0Box0111_14_valid,leaf_relativeHlawka330Band0Box0111_15_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band0Box0111_16_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0111 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(53/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0111.orders model_relativeHlawka330Band0Box0111.signs := by
    simpa only [model_relativeHlawka330Band0Box0111,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0111.orders model_relativeHlawka330Band0Box0111.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0111.orders model_relativeHlawka330Band0Box0111.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0111.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0110_0_valid
    · exact cap_relativeHlawka330Band0Box0110_3_valid
    · exact cap_relativeHlawka330Band0Box0110_2_valid
    · exact cap_relativeHlawka330Band0Box0110_4_valid
    · exact cap_relativeHlawka330Band0Box0110_1_valid
    · exact cap_relativeHlawka330Band0Box0110_5_valid
    · exact cap_relativeHlawka330Band0Box0110_6_valid
    · exact cap_relativeHlawka330Band0Box0110_7_valid
    · exact cap_relativeHlawka330Band0Box0110_8_valid
  have hExtra : model_relativeHlawka330Band0Box0111.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0111.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0111,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0111.signs i (model_relativeHlawka330Band0Box0111.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0111 p (33/10 : ℝ) (53/16:ℚ) (53/37:ℚ) supportGridRelative53d16n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative53d16n64,support_relativeHlawka330Band0Box0111,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0111 valid_relativeHlawka330Band0Box0111
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(53/16 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0110 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0111 p ha hb X h he ht

#print axioms solution
