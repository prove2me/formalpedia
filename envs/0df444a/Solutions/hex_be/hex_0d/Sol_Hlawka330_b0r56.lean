-- Prove2me | solution 1 for Hlawka330.b0r56
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:32:01.271989+00:00
-- url     : https://prove2.me/submissions/7d47353c-67fd-482f-978c-d09ee26004fb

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

def gridExponentsRelative533d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224020154525, 10224020154528), (10449523619981, 10449523619984), (10676497519665, 10676497519668),
  (10904929279816, 10904929279819), (11134806618128, 11134806618131), (11366117532848, 11366117532851), (11598850292444, 11598850292447),
  (11832993425786, 11832993425789), (12068535712818, 12068535712821), (12305466175686, 12305466175689), (12543774070305, 12543774070308),
  (12783448878310, 12783448878313), (13024480299408, 13024480299411), (13266858244068, 13266858244071), (13510572826558, 13510572826561),
  (13755614358291, 13755614358294), (14001973341472, 14001973341475), (14249640463027, 14249640463030), (14498606588793, 14498606588796),
  (14748862757962, 14748862757965), (15000400177761, 15000400177764), (15253210218357, 15253210218360), (15507284407970, 15507284407973),
  (15762614428194, 15762614428197), (16019192109501, 16019192109504), (16277009426933, 16277009426936), (16536058495959, 16536058495962),
  (16796331568497, 16796331568500), (17057821029097, 17057821029100), (17320519391258, 17320519391261), (17584419293899, 17584419293902),
  (17849513497952, 17849513497955), (18115794883091, 18115794883094), (18383256444574, 18383256444577), (18651891290205, 18651891290208),
  (18921692637405, 18921692637408), (19192653810387, 19192653810390), (19464768237432, 19464768237435), (19738029448259, 19738029448262),
  (20012431071488, 20012431071491), (20287966832191, 20287966832194), (20564630549524, 20564630549527), (20842416134439, 20842416134442),
  (21121317587478, 21121317587481), (21401328996630, 21401328996633), (21682444535270, 21682444535273), (21964658460154, 21964658460157),
  (22247965109486, 22247965109489), (22532358901049, 22532358901052), (22817834330381, 22817834330384), (23104385969027, 23104385969030),
  (23392008462833, 23392008462836), (23680696530295, 23680696530298), (23970444960961, 23970444960964), (24261248613880, 24261248613883),
  (24553102416097, 24553102416100), (24846001361194, 24846001361197), (25139940507872, 25139940507875), (25434914978580, 25434914978583),
  (25730919958175, 25730919958178), (26027950692629, 26027950692632), (26326002487771, 26326002487774), (26625070708060, 26625070708063),
  (26925150775396, 26925150775399)
]

def supportGridRelative533d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative533d160n64[i.val]!⟩

theorem supportGridValidRelative533d160n64 : supportGridRelative533d160n64.Valid (533/373:ℚ) (533/373:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (133/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1158931039239/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1597519321507/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6158931039239/5000000000000 : ℝ) ^ (133/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6158931039239/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(133/40:ℚ)) ⟨6158931039239, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2783076279997/2000000000000 : ℝ) ^ (133/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2783076279997/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(133/40:ℚ)) ⟨2783076279997, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (133/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(176732719/146300000:ℚ),(645793089/292600000:ℚ),(22401/31250:ℚ),(1158931039239/5000000000000:ℚ),(1597519321507/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0560_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005889/10000000000000:ℚ),(119493/50000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0560_0_valid : cap_relativeHlawka330Band0Box0560_0.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0560_0) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0560_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(119493/50000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0560_1_valid : cap_relativeHlawka330Band0Box0560_1.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0560_1) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0560_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(238821/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0560_2_valid : cap_relativeHlawka330Band0Box0560_2.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0560_2) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0560_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0560_3_valid : cap_relativeHlawka330Band0Box0560_3.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0560_3) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0560_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(238821/100000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0560_4_valid : cap_relativeHlawka330Band0Box0560_4.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0560_4) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0560_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(298231/25000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0560_5_valid : cap_relativeHlawka330Band0Box0560_5.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0560_5) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0560_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0560_6_valid : cap_relativeHlawka330Band0Box0560_6.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0560_6) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0560_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(298231/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0560_7_valid : cap_relativeHlawka330Band0Box0560_7.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0560_7) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0560_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2488074228493/2500000000000:ℚ),(2147027/100000000:ℚ),(2147027/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0560_8_valid : cap_relativeHlawka330Band0Box0560_8.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0560_8) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0560 : ChartReplay 64 88 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative533d160n64 (by decide) (533/373:ℚ) 8958467470770376360359612554426994049851022121965364362378702173178803593481046644110936391811735027494250963027101355647109450844751963504365734977508331174436690229899806333433202547044734070738971835255966098355124288924155820941787380158739484736879156404130437613444359787239899904112322377200549437780791335996347021057023176193916017088383953469726470481227374616558710890695366620296687448599174825583286264840568400206443812515679618032349450377930559054963213747813760106070435983093525395528808890531541658745994929763324586025862059903831376422323721855622556248491550971969855326232830511968014326480927785425466883565598111811097592027631225020410940484118134770427877163011745001552105094171803041477884483494455719257293127682431400172738790730347398259757488954759464480165005418763075162744403495152846652052928887357555475281954414629656251544533280295489697688167771466105206206028298369294509486494840452479482616105721493230183789436159007325712045174403343131898534652942423089932938996507988599892672080586490224935273892740089036900025834837163998808679698403358785666285431909947190452005052423514836065596510025584833462399805070135710943160616678064796780607037614278658162329275517674184957565669273282283877698061144725522241077728595339605659235926216117066942507408756361198529478738230493069670038960201172762777160464646899764450719458721237000072870580846719552604778092987543329732170447624800423423596521413276441340675374671184917585389378675717599768365829119557824551929443138902759352753909374388230767424523563288379376331636027880032186171606274889140625702927528422602205304562924371876184061819008988907808808283528223994805531302287397868828007220159767929158162527874735952036582569085508185280576662687675025995293515710189337483607778082003786895574431570292877333239460494948964019933751435185531266820855630815441667084814817154037345279947645204640710901043241624821717006702343591122016295897261760387515255443287483627171193397390776479730588486114218843359139069580430681363316683063506638637192525558651081513675506377193422149366389090668085458752224971741929606462660844212631354012047291075901846912580040648051019230480618063613937947712368194760278661403956093836151940853426681953365145867740015037543634378659774502 j.val
  caps := ![cap_relativeHlawka330Band0Box0560_0,cap_relativeHlawka330Band0Box0560_1,cap_relativeHlawka330Band0Box0560_2,cap_relativeHlawka330Band0Box0560_3,cap_relativeHlawka330Band0Box0560_4,cap_relativeHlawka330Band0Box0560_5,cap_relativeHlawka330Band0Box0560_6,cap_relativeHlawka330Band0Box0560_7,cap_relativeHlawka330Band0Box0560_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0560_0 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3687054826578078230775276283605272571842379515440564953318791269428143463068542726439904102829901000907540468581085549248789900901661071553923387277902669240125348018358616369885893612233813029681492779829962675716665087267585543211319569612476672 (-621281790275537926642257/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0560_1 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3686220517319096004542992458971071752103767799916222179172107407007924638526382787045806530579046197846899986113134781191736206269245617073144655476719083679531561108518406340022430938780286448009352826666105400843796925229663440583578254746468480 (-310570603761181659012423/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0560_2 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3685445933673764087938862803285283618455692732768965112512707144867270654401708521081794358194824647218226107446368775931619764130326824178346982213620753175922122392207776029520223773792567705561002417575902822444114593654800262908124101103259907 (-62101067974278983943/14630000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0560_3 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3672093286865784889626732117318445367645231904639820850362592634252688151173679851341783751589624408256992969535573760793232725448287714011681193243906215885300810987979860880891073091764582664322343160303436852219835351910929896248599780263993474 (-618760710357945563462589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0560_4 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3688076309085946894455146485613455385808591941534975286270289413929979516023222839646559483735609786902651131777792830889633765155895501095145034169693382218649906143185265843806793529906997873311070922551293140250295873422900074136545616802812166 (-310726957240333005347589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0560_5 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3688327088941257959765229657192739431172856662718259615216318356213207294540128299312343695643821059236822610840277824094295564043277980120981096114336680460799805951204151148099550479822238777580841757557701947503479767762861851046586651015057667 (-155374045528230730285083/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0560_6 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3687039589123222200585898741691863528624034311801158868322325236162525291130150946503268133335081999734618986567068274483013404923101086429433664178313540712243768169508269227973093335743172442861287120913593309506461316131418962411984883780096259 (-621279225918811210882589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0560_7 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3687518670332065584709908355560190772694421592901884324468284599762116540871562584876036904387406634483650210110914233621374410181669486722521181716436887849771134070705729813579470298614239743325086653235463326190358660574605531791666484983566595 (-621359942366764549772589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0560_8 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3686238098997776044489499366992474009522506227836400325679833181733119586525536188886876640834586444694776054114430719817240626219226257875869360291873040036351648979921031390076322817510593430739691242086432057900810436973045066483009459584176387 (-310572080037094521079971/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0560_9 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3686471609737583756196970106263538586155447235663258358903591361043956280170271321363222802424562969352827122688186968879847288497275201275254353099142128471989563637390274407371473753757196227794008164293725361368733653454806566117824681535307906 (-621183516558949084102589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0560_10 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3687765985945503861469150202467223904126680446720233001444994576928921292486273689391673183240431159739431259480217129045490788460078650248007714585579701635982581330729071324990681831949050249058850995307703930722889365402143417479085796365635840 (-155350406521054648872583/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0560_11 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3686798394538657732095824137295771795396721906561760296730264640185943126569354516946783481436032118473708381289763175100333932312553395794396034883152092317721564438612316228402377021676332101684256146441195934770951282796255293366046289812426880 (-621238570230669163442589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0560_12 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3688259080403429150133757738450084481278102213333469852130191379359269453404184275531018972048950185370047507939892717109821823261744879153072430597970338556581419215651643748384275440421752915024791731413874501257307435917804481327914507465593091 (-310742358585001788627411/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0560_13 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3687741111126038055451435693564968732125573092281262370167752832588820924927476175559448384512256403041187366983094347462665215915357407217953066283739946927994098097044309227019126770445395914858124087648180309016185987777093539894487462545318018 (-621397428242783291692589/146300000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0560 : ChartTree 88 9 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0560_0)
            (.leaf leaf_relativeHlawka330Band0Box0560_1))
          (.leaf leaf_relativeHlawka330Band0Box0560_2))
        (.leaf leaf_relativeHlawka330Band0Box0560_3))
      (.leaf leaf_relativeHlawka330Band0Box0560_4))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band0Box0560_5)
            (.leaf leaf_relativeHlawka330Band0Box0560_6))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band0Box0560_7)
            (.leaf leaf_relativeHlawka330Band0Box0560_8)))
        (.leaf leaf_relativeHlawka330Band0Box0560_9))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0560_10)
            (.leaf leaf_relativeHlawka330Band0Box0560_11))
          (.leaf leaf_relativeHlawka330Band0Box0560_12))
        (.leaf leaf_relativeHlawka330Band0Box0560_13)))

private def supportIndex_relativeHlawka330Band0Box0560 {n : ℕ} (start : ℕ) (h : start+n≤88)
    (j : Fin n) : Fin 88 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0560_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0560.support (supportIndex_relativeHlawka330Band0Box0560 0 (by decide) j)).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0560_through88 : ∀ j : Fin 24, ((model_relativeHlawka330Band0Box0560.support (supportIndex_relativeHlawka330Band0Box0560 64 (by decide) j)).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0560 : ∀ j, ((model_relativeHlawka330Band0Box0560.support j).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0560 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0560_through64 a
    rwa [hEq] at hValid
  by_cases ht88 : j.val<88
  · let a : Fin 24 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0560 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0560_through88 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0560_0_valid : leaf_relativeHlawka330Band0Box0560_0.Valid model_relativeHlawka330Band0Box0560 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0560) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0560_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0560_1_valid : leaf_relativeHlawka330Band0Box0560_1.Valid model_relativeHlawka330Band0Box0560 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0560) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0560_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0560_2_valid : leaf_relativeHlawka330Band0Box0560_2.Valid model_relativeHlawka330Band0Box0560 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0560) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0560_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0560_3_valid : leaf_relativeHlawka330Band0Box0560_3.Valid model_relativeHlawka330Band0Box0560 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0560) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0560_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0560_4_valid : leaf_relativeHlawka330Band0Box0560_4.Valid model_relativeHlawka330Band0Box0560 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0560) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0560_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0560_5_valid : leaf_relativeHlawka330Band0Box0560_5.Valid model_relativeHlawka330Band0Box0560 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0560) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band0Box0560_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0560_6_valid : leaf_relativeHlawka330Band0Box0560_6.Valid model_relativeHlawka330Band0Box0560 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0560) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0560_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0560_7_valid : leaf_relativeHlawka330Band0Box0560_7.Valid model_relativeHlawka330Band0Box0560 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0560) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band0Box0560_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0560_8_valid : leaf_relativeHlawka330Band0Box0560_8.Valid model_relativeHlawka330Band0Box0560 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0560) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band0Box0560_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0560_9_valid : leaf_relativeHlawka330Band0Box0560_9.Valid model_relativeHlawka330Band0Box0560 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0560) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0560_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0560_10_valid : leaf_relativeHlawka330Band0Box0560_10.Valid model_relativeHlawka330Band0Box0560 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0560) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0560_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0560_11_valid : leaf_relativeHlawka330Band0Box0560_11.Valid model_relativeHlawka330Band0Box0560 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0560) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0560_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0560_12_valid : leaf_relativeHlawka330Band0Box0560_12.Valid model_relativeHlawka330Band0Box0560 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0560) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0560_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0560_13_valid : leaf_relativeHlawka330Band0Box0560_13.Valid model_relativeHlawka330Band0Box0560 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0560) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0560_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0560 : tree_relativeHlawka330Band0Box0560.Valid model_relativeHlawka330Band0Box0560 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0560_0_valid,leaf_relativeHlawka330Band0Box0560_1_valid⟩,leaf_relativeHlawka330Band0Box0560_2_valid⟩,leaf_relativeHlawka330Band0Box0560_3_valid⟩,leaf_relativeHlawka330Band0Box0560_4_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0560_5_valid,leaf_relativeHlawka330Band0Box0560_6_valid⟩,⟨leaf_relativeHlawka330Band0Box0560_7_valid,leaf_relativeHlawka330Band0Box0560_8_valid⟩⟩,leaf_relativeHlawka330Band0Box0560_9_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0560_10_valid,leaf_relativeHlawka330Band0Box0560_11_valid⟩,leaf_relativeHlawka330Band0Box0560_12_valid⟩,leaf_relativeHlawka330Band0Box0560_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0560 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(533/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0560.orders model_relativeHlawka330Band0Box0560.signs := by
    simpa only [model_relativeHlawka330Band0Box0560,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0560.orders model_relativeHlawka330Band0Box0560.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0560.orders model_relativeHlawka330Band0Box0560.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0560.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0560_0_valid
    · exact cap_relativeHlawka330Band0Box0560_1_valid
    · exact cap_relativeHlawka330Band0Box0560_2_valid
    · exact cap_relativeHlawka330Band0Box0560_3_valid
    · exact cap_relativeHlawka330Band0Box0560_4_valid
    · exact cap_relativeHlawka330Band0Box0560_5_valid
    · exact cap_relativeHlawka330Band0Box0560_6_valid
    · exact cap_relativeHlawka330Band0Box0560_7_valid
    · exact cap_relativeHlawka330Band0Box0560_8_valid
  have hExtra : model_relativeHlawka330Band0Box0560.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0560.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0560,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0560.signs i (model_relativeHlawka330Band0Box0560.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0560 p (133/40 : ℝ) (533/160:ℚ) (533/373:ℚ) supportGridRelative533d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative533d160n64,support_relativeHlawka330Band0Box0560,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0560 valid_relativeHlawka330Band0Box0560
private def model_relativeHlawka330Band0Box0561 : ChartReplay 64 99 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative533d160n64 (by decide) (533/373:ℚ) 2413436792723266746763290789790777088877313536448274033720501625870319547467803520165915125013469996476943235545489744320287417614596760881855392693355939859223689869434992271756114584065982406610871908729516110473000775457478808988444034465043910532048918234903752239240858174219764268206396837811222040300493373697788120221821040138907938000952904263555191188568795845744385774852976809629068550108212846761287161833612961239838134037625891510526307482405993538402037591059818108231737354318290201340696759717695459142530509436163593193277051597608535321493936116730473222185219114646364852956491929299765223020291043063472111751098270943302471246516818465722556101902048831434532999000776935660167489576105574130490610080986251186375432944680341013562975451509190234084746462377016804442437955349010094856888924207611632582156547854959824753840706088300351901059762080422979623170841799299694218453292215823711188295383510904939482384333713641838672651362973068537616485138983113438715912669500856207951638522420482218391748681967846166311667858546800362489204163093775316311325155615713003891505984586864005097718365438594584044065272213450629761672706645302065305738496507517440470472045475124568046986382545950683895906123445505475811069991795907034806078086530451354805584361418409093305237089129114963629922787535326997634247758768870795886239989737547336661525264683260694821467512486638814059128505587721009728614965146470473279919745183578948999485091767860727768308154022981904572860447584116197478109528891299484220856126183229798483110626964357662833673550362975309247897940125652419381658431344926332662567018690063149098019047322060730809630383373016379893936650416564319570619011905503362014327816978927402761041966482187845713748163618243971481404022547033390165787269096155326855984202450010971796497238154902310166589638743470651665180145578757225429947869852831318772883642773738515786129089855752071813738435413678165549112628113988880340501055886950499097845456216524610408296709690628432373542979343309065518779036736216140265033836782263008057152945137248327038269181926350063280316376681969414927047766394678849760222486920408851848874176256415148984490360349934928437384261290984846839288258469713257125181996026764661450653209927081112242998876421616677482192154860378880615703155638404288994186656803439307454481268231187900637730387517759469737444994711525268961421496390263407102511488102572440706979684179085485059743290329425979791889635810168025509225055450581861597690178390822691852034929158387224212609220303522192850838051010 j.val
  caps := ![cap_relativeHlawka330Band0Box0560_0,cap_relativeHlawka330Band0Box0560_1,cap_relativeHlawka330Band0Box0560_2,cap_relativeHlawka330Band0Box0560_3,cap_relativeHlawka330Band0Box0560_8,cap_relativeHlawka330Band0Box0560_5,cap_relativeHlawka330Band0Box0560_6,cap_relativeHlawka330Band0Box0560_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0561_0 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3688240482894424658434832530907830327842193697218149430163339831334959099563085084320748814140497715806659970203351276276064451682989281877015788369783794110772092294466304744738323526444857033997655929258810762263123591526143231319351505838084352 (-155370391366167958487583/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0561_1 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3687970714826138219312425726737245269818290211753544629898279363735471835778714288822729813525120456893764262624116482742427354152569598571801555837658877642239726452975437280753092339108169800689451479709542069011568971803813718425840096399003906 (-621436115652031081302589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0561_2 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3688147078598502010697785682712570627333673742746876102107887300560662120241980569404959775754975665927977706736127498762357606655350632592159926672736914988413304819764243360780115700413648918417209823276348200342047051011904388333481024036212992 (-621465833197715542552589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0561_3 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3687942219483210709267670768266505011944113193668700886280557810712640832515699787793317731550499252363537090455860261367378459450119041914320712673434887104906090120889823509750966400662725596745327954223674757021205584020319700549833243587973378 (-310715653646477771667589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0561_4 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3688041770854939225780226506400839469871241952648126659300463817237188894763578105679006791505001807383921563304700666544587459495653579477401651295537332170995975563751784416940663483896726242681238921413407560371485893462737229029142561993986307 (-621448084417049493172257/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0561_5 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3687980899176307810886523479529094686133436567913629146509674453067349622873253667520296824885352527879724224794283549125241227913163531632775260809996376127190728057661674960226320023718457967037391500641420339391933857310488849604413214753493251 (-621437835625470397742589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0561_6 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3686738825206595519028637360040817002508587719064042901043122358364555783234988459698485709730347116746670985319340017070705297645718118817063948771050349000157694218495855279258141519914008419828279411765835718612966654828364101525106784824660224 (-621228553860947146712979/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0561_7 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3686648494448575232153959390757559497219309066390123692174753671355321607052481774508770516542588708976171734323173223439459862563135430776511035440100508438318186389716300161178500872348256827843290860180830672355672963365827236731005827963621634 (-621213330247810351697411/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0561_8 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3686793341433970214571613077072134762388809430387240936050341571297362617731432183757308121324391401662492710255630933836389430083465964610125741198830053527621314154503580302879833714548958570326762197467831928887388521969972376319680473912774912 (-621237741352346221152507/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0561_9 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3686810766831062291641107129805954847318200760072907764833520586366075517929505990225976578330938846615021405271060046034679128764236750345372217670950925997730437002463824257497943966946595763246926735485636210528523412884218798126369112323199234 (-621240655704308226867353/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0561_10 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3686101352608039820159596091480039014728959408702176338702068418988850727713341126839220607155031487162383196763715919158896679246028558547426642841782730348972911619128387727970955194667079488172886710029792124803462087261388292029993992177418370 (-310560560636204651132589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0561_11 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3688101027623825135624628842243002731483469258810662384369978819431976002279846415678185779294341458402613737322504748707199181926397838568712704565935958996773190014854796362591958343759616521756180596961055974843321916831391628382260823392981254 (-310729034212288618902589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0561_12 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3688311304500842904678479744520347043262234736055032758253638737353544919062396016031731545130321672038799044131636980010435096309367946702951376375445182862312473281199557488639288467546077826747929526841672118786174810479144059806026808356442371 (-12429870381763982529/2926000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0561_13 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3684320211346518958835498814168731683901148625357818803114611258926270827889365965486652456105499202728501217065340794218967263674541055213469963726767680458648623443669652284114748350822969102515133850667719273841453226849103222242313502844338306 (-62082099577592504241/14630000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0561 : ChartTree 99 8 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0561_0)
            (.leaf leaf_relativeHlawka330Band0Box0561_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0561_2)
            (.leaf leaf_relativeHlawka330Band0Box0561_3)))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0561_4)
            (.leaf leaf_relativeHlawka330Band0Box0561_5))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0561_6)
              (.leaf leaf_relativeHlawka330Band0Box0561_7))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0561_8)
              (.leaf leaf_relativeHlawka330Band0Box0561_9)))))
      (.leaf leaf_relativeHlawka330Band0Box0561_10))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band0Box0561_11)
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band0Box0561_12)
        (.leaf leaf_relativeHlawka330Band0Box0561_13)))

private def supportIndex_relativeHlawka330Band0Box0561 {n : ℕ} (start : ℕ) (h : start+n≤99)
    (j : Fin n) : Fin 99 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0561_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0561.support (supportIndex_relativeHlawka330Band0Box0561 0 (by decide) j)).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0561_through99 : ∀ j : Fin 35, ((model_relativeHlawka330Band0Box0561.support (supportIndex_relativeHlawka330Band0Box0561 64 (by decide) j)).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0561 : ∀ j, ((model_relativeHlawka330Band0Box0561.support j).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0561 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0561_through64 a
    rwa [hEq] at hValid
  by_cases ht99 : j.val<99
  · let a : Fin 35 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0561 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0561_through99 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0561_0_valid : leaf_relativeHlawka330Band0Box0561_0.Valid model_relativeHlawka330Band0Box0561 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0561) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0561_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0561_1_valid : leaf_relativeHlawka330Band0Box0561_1.Valid model_relativeHlawka330Band0Box0561 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0561) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0561_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0561_2_valid : leaf_relativeHlawka330Band0Box0561_2.Valid model_relativeHlawka330Band0Box0561 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0561) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0561_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0561_3_valid : leaf_relativeHlawka330Band0Box0561_3.Valid model_relativeHlawka330Band0Box0561 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0561) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0561_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0561_4_valid : leaf_relativeHlawka330Band0Box0561_4.Valid model_relativeHlawka330Band0Box0561 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0561) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0561_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0561_5_valid : leaf_relativeHlawka330Band0Box0561_5.Valid model_relativeHlawka330Band0Box0561 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0561) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0561_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0561_6_valid : leaf_relativeHlawka330Band0Box0561_6.Valid model_relativeHlawka330Band0Box0561 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0561) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0561_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0561_7_valid : leaf_relativeHlawka330Band0Box0561_7.Valid model_relativeHlawka330Band0Box0561 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0561) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0561_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0561_8_valid : leaf_relativeHlawka330Band0Box0561_8.Valid model_relativeHlawka330Band0Box0561 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0561) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0561_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0561_9_valid : leaf_relativeHlawka330Band0Box0561_9.Valid model_relativeHlawka330Band0Box0561 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0561) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0561_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0561_10_valid : leaf_relativeHlawka330Band0Box0561_10.Valid model_relativeHlawka330Band0Box0561 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0561) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0561_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0561_11_valid : leaf_relativeHlawka330Band0Box0561_11.Valid model_relativeHlawka330Band0Box0561 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0561) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0561_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0561_12_valid : leaf_relativeHlawka330Band0Box0561_12.Valid model_relativeHlawka330Band0Box0561 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0561) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0561_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0561_13_valid : leaf_relativeHlawka330Band0Box0561_13.Valid model_relativeHlawka330Band0Box0561 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0561) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0561_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0561 : tree_relativeHlawka330Band0Box0561.Valid model_relativeHlawka330Band0Box0561 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0561_0_valid,leaf_relativeHlawka330Band0Box0561_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0561_2_valid,leaf_relativeHlawka330Band0Box0561_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0561_4_valid,leaf_relativeHlawka330Band0Box0561_5_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0561_6_valid,leaf_relativeHlawka330Band0Box0561_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0561_8_valid,leaf_relativeHlawka330Band0Box0561_9_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band0Box0561_10_valid⟩,⟨leaf_relativeHlawka330Band0Box0561_11_valid,⟨leaf_relativeHlawka330Band0Box0561_12_valid,leaf_relativeHlawka330Band0Box0561_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0561 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(533/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0561.orders model_relativeHlawka330Band0Box0561.signs := by
    simpa only [model_relativeHlawka330Band0Box0561,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0561.orders model_relativeHlawka330Band0Box0561.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0561.orders model_relativeHlawka330Band0Box0561.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0561.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0560_0_valid
    · exact cap_relativeHlawka330Band0Box0560_1_valid
    · exact cap_relativeHlawka330Band0Box0560_2_valid
    · exact cap_relativeHlawka330Band0Box0560_3_valid
    · exact cap_relativeHlawka330Band0Box0560_8_valid
    · exact cap_relativeHlawka330Band0Box0560_5_valid
    · exact cap_relativeHlawka330Band0Box0560_6_valid
    · exact cap_relativeHlawka330Band0Box0560_7_valid
  have hExtra : model_relativeHlawka330Band0Box0561.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0561.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0561,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0561.signs i (model_relativeHlawka330Band0Box0561.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0561 p (133/40 : ℝ) (533/160:ℚ) (533/373:ℚ) supportGridRelative533d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative533d160n64,support_relativeHlawka330Band0Box0561,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0561 valid_relativeHlawka330Band0Box0561
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (133/40 : ℝ)≤p) (hb : p≤(533/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0560 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0561 p ha hb X h he ht

#print axioms solution
