-- Prove2me | solution 1 for Hlawka330.b0r55
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:31:57.818479+00:00
-- url     : https://prove2.me/submissions/fe94fecf-9a9e-4373-8fc3-d92849bcc4f5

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
private def cap_relativeHlawka330Band0Box0550_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(119493/50000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0550_0_valid : cap_relativeHlawka330Band0Box0550_0.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0550_0) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0550_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005889/10000000000000:ℚ),(119493/50000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0550_1_valid : cap_relativeHlawka330Band0Box0550_1.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0550_1) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0550_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(238821/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0550_2_valid : cap_relativeHlawka330Band0Box0550_2.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0550_2) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0550_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(298231/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0550_3_valid : cap_relativeHlawka330Band0Box0550_3.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0550_3) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0550_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0550_4_valid : cap_relativeHlawka330Band0Box0550_4.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0550_4) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0550_5 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9985980005889/10000000000000:ℚ),(680293/50000000:ℚ),(238821/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0550_5_valid : cap_relativeHlawka330Band0Box0550_5.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0550_5) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(19129306863/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19129306863/5000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0550_6 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1991286567193/2000000000000:ℚ),(587287/20000000:ℚ),(4767/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0550_6_valid : cap_relativeHlawka330Band0Box0550_6.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0550_6) (p:=(133/40:ℚ)) (caps:=![⟨(19129306863/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19129306863/5000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0550_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(238821/100000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0550_7_valid : cap_relativeHlawka330Band0Box0550_7.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0550_7) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0550_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2488074228493/2500000000000:ℚ),(2147027/100000000:ℚ),(2147027/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0550_8_valid : cap_relativeHlawka330Band0Box0550_8.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0550_8) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0550_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0550_9_valid : cap_relativeHlawka330Band0Box0550_9.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0550_9) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0550_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(298231/25000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0550_10_valid : cap_relativeHlawka330Band0Box0550_10.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0550_10) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0550 : ChartReplay 64 124 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative533d160n64 (by decide) (533/373:ℚ) 401895763032902015856873421391077535580410622544416593073576807260590464654609324208414917028595394974036756606648296264982541064947397839489818936280650412971792897120336921403223931331863944889933353775462347375896688363940963695117912001914642624503298164381147765683161945439590687153762120287628404138788385761004875541579021820976397541899219031245276281768387262786322692943298115842349109163936688923310288190455388572720879007351361836411434772672267597671654810136150599409772918855135325463358933419268977882259083853924528786427876373091302234264639943222054692043727978304052084019108977222062650773103306035606792392074205390635184146661289287802912417079831406745206307715464714250317728858510130270025315463190200972902621637578068400302634885037420058971732212245807770984516538587681355818337879214394774649504411614173798861016972626227741463656037019961800089269837606919103463582197501381332000943592518343520630470181233941606303733397327165739774634954445689891998041897588296624638189555193674592881465495151676808559160050228787689163483976304218596790227033308869282620536635371438887518036623829337761461916090252754899529570209847447436482018127408172950336575633180040468817447813906663391801577318176705539777457111128107489722324013184833224249857460303234938336136352601266292719776258788052782247081809373816975496572319020002532708673420873555763939646072260568266732873491950519431665146189584359845518443041559523076463676906860619591315518908994674657242702994216778608344995129397402914798920215221072794368237507691961728852303981949531552994231674231468788204236961976447093217303401997817928744447817560440311214162484194182605564314706349668802836722102974138486120483239975498414175064419566868181683961828384825608019408808534775329346319753206553566169339378989348383234248802539435341023803515354743137487680396536774664018332489937372379923248987380437362496612186968186101711133635933010085737743712008495018341611890951841681136874534188836448724198282929747783224158120039860179067526180243758872311640073340998669318405211490903130182701305379697279492528220411169857880522923751595270149778251387964461268246030506666142200169277490192995632503057434718129665216015123039779103913678162257262232423085425032954329471043175056029164444937584611320316370260338874307759062582350210089175144305258117962655908449022624624779420838522123824400201475301836409742097275326062487391350178223235962676077229732392544654106762456739858064437178791296216706908209329690702426442988589863601156180553968134817275532926719960094273774696519463988499618943665902831589831963238191065399291096026385124285709262318076727597017999349893060102730538403175651147377962775278977467600766266174294366787860448014587368883839272220351084328449342096313951216339528074483440876311504503283440464630559701674435141566565929604801963396506507763768494780791386966109990793315562397846285405845285111857577836411179975402471690961844595628332577178919015422772702792975964316353365534798618670515976224273223546322766244052497413508676503267920930727370181866082265156542930046433142512658474403055770507613661793584118980182139785194548027859092280518364427860852839574952074100803 j.val
  caps := ![cap_relativeHlawka330Band0Box0550_0,cap_relativeHlawka330Band0Box0550_1,cap_relativeHlawka330Band0Box0550_2,cap_relativeHlawka330Band0Box0550_3,cap_relativeHlawka330Band0Box0550_4,cap_relativeHlawka330Band0Box0550_5,cap_relativeHlawka330Band0Box0550_6,cap_relativeHlawka330Band0Box0550_7,cap_relativeHlawka330Band0Box0550_8,cap_relativeHlawka330Band0Box0550_9,cap_relativeHlawka330Band0Box0550_10]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0550_0 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3687137108834303426353832428429062424223322292511655641639077264804115187231018469495482423483996739502921605353704024295303409301200571564103668331321302785583278095651219986620524191067270908438364703401419986970364032566388167702662996007522560 (-12425913070964050809/2926000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_1 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3686820013491701724413557886365265224411242468490054662900790247964888436511287203189393400557983854333313180391416001260413685128158851195635963371052520256374973968064315244094190126791548477115628075786481718518137261391392422662849718887059712 (-621242220799756083582589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_2 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3672781186323489191850154406773955047367518211655356632417750730672316564578433893634104007418178580842880237997097554064633962931199639626784510604293525966484289478927483269096713238979959051260068580839571630945383320980125679605074369500188800 (-309438310388453694192589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_3 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3688102329970393981898108122842357907310309529228685447245425970103001033194747924026150615574595853642903571895677302114935441371330685941127731005305729106287123560553700952243831509600019342627817979995160588173106495669777443661305378841497857 (-621458293103646243607743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_4 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3685990627102750063499132762308710853759987585530936319212303550871833434459718893823944458509251952115077824402977885929949447926128908855527242126663199670941132701341039503228795016573135757677701637769472627930683711544928135237997897652048129 (-124220491101274095830409/29260000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_5 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3682965562539389381790614006977248951470503613141866457648140288681515558607449928603109630866410283048900530084436932766126287130900934768017065997203585099682044200308277773295723021925075921600527494136863243004400843313052113096994069707059330 (-620592730726805894342589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_6 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3688213498273516834036488841970067957792902483267765353163204494150993414775758375882705252329413220402912448060849125062012680751203394029350024021752859327565954131838988073916845637200463257664831483319688473037093096525991419877918433751535873 (-310738517079930571352257/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_7 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3686178034774017383261850807405303542554375119418169456095466211806567711061043320823545377301985689586526514843785569931478373877534210167161372952584156784409248789396827531246500872846859494654671833854991631289640595237414068070082138632032513 (-621134057748892322227743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_8 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3686946262968092948732122227308957089457260310883193103382873244192539645215855486061470832967104285905580095594946068862317682595888862115432591988098277650322993907253014886219719967051243759184412775313278941515231620644090160269665129527972097 (-621263484484281612418287/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_9 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3683323916221293775577696451834962967946906847983136733234569789850968135271549386353123844151002315926726131873194305073530797263283896527215891200851768209988159216969982910338112819474975887994815761038731132798010994627579183660895036948373634 (-620653108914923506837411/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_10 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3687616320277803368566224866372128772439669678046906112251998153683933053241549375385789381835072943565613593058457568084148640458082767088340099613751065695471134513232038526513718707508553617651205926766064261488263556472552162521462814641688832 (-155344100240317018152583/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_11 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3687845012335306490620715613773405556804938342066374177410762757774342224014126889622302940587272717596258247279515485502174890228241228549549288649464224120513080978321760997063288269718007296099231569412271198987339652315103372927918143733698816 (-62141493167242424613/14630000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_12 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3687753170855265956282764211772454547393338669902121091767355099923223407609682493164181379503742851821447183056121430705684241975603493550234525422764083866994688448579357012331357188374152679941605064987969952506044677778228035002399108241928320 (-310699733760993453597411/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_13 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3686298137174603742224819999033909468563844929659825173902386849793371214346461450899036246724030685451385014574982948295622756923434900184713095607837067139452072138007473624150213413724344722603101824552272906734153146653200029958140742042583168 (-310577138574477283789971/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_14 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3687918438634861638988205478663597228898687224571926151122132928173965877317916442049643243571664935862637260089970137500129465921188928144265756893057579039808463377140300403780726845890818337288502996627122208536205173467345655085384732251459849 (-621427303015442685407411/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_15 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3687102544556364190860825905280202609599161118257952714237431230885348328150950242334953362172289464403637759397338954789584046086332451917568452610575335406364086571687208804177375584243941471408844928313893256650904926323156769187465626123440384 (-621289823970425915282589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_16 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3687580688075678104986960311424842014147840820758128879880930967973701512385271902352263717198892816423898645668532021702146276252271936478477787533871058294680604125340980700740157739573341052790784472313971781987483165786165214634283030228963584 (-155342601273792889651309/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_17 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3688214982948605609746638396351839617093878867387424671485546229250248204685816232469069385901863006346947904818649729846268372721482332159638741683770954540018724450592177135651974843151275355755910513327554940707315825191423504571600504066609408 (-621477273614429613/146300000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0550_18 : ReplayLeaf 124 11 := (decodeReplayLeaf 16 3688249703508132805558892421145735078688190515586181641912979965716791551839421735871407631798365771281958974673909293397526765453337837764889997054551718998814677962557623448056983325939564407318994655852674752544838957398600320937008783060611200 (-621483116074881574207767/146300000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0550 : ChartTree 124 11 :=
  .split 1 true
    (.split 2 false
      (.split 0 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0550_0)
          (.leaf leaf_relativeHlawka330Band0Box0550_1))
        (.leaf leaf_relativeHlawka330Band0Box0550_2))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0550_3)
                (.leaf leaf_relativeHlawka330Band0Box0550_4))
              (.leaf leaf_relativeHlawka330Band0Box0550_5))
            (.split 0 true
              (.split 2 false
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0550_6)
                  (.leaf leaf_relativeHlawka330Band0Box0550_7))
                (.leaf leaf_relativeHlawka330Band0Box0550_8))
              (.leaf leaf_relativeHlawka330Band0Box0550_9)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0550_10)
            (.leaf leaf_relativeHlawka330Band0Box0550_11)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band0Box0550_12)
          (.leaf leaf_relativeHlawka330Band0Box0550_13))))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band0Box0550_14)
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0550_15)
            (.leaf leaf_relativeHlawka330Band0Box0550_16))
          (.leaf leaf_relativeHlawka330Band0Box0550_17))
        (.leaf leaf_relativeHlawka330Band0Box0550_18)))

private def supportIndex_relativeHlawka330Band0Box0550 {n : ℕ} (start : ℕ) (h : start+n≤124)
    (j : Fin n) : Fin 124 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0550_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0550.support (supportIndex_relativeHlawka330Band0Box0550 0 (by decide) j)).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0550_through124 : ∀ j : Fin 60, ((model_relativeHlawka330Band0Box0550.support (supportIndex_relativeHlawka330Band0Box0550 64 (by decide) j)).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0550 : ∀ j, ((model_relativeHlawka330Band0Box0550.support j).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0550 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0550_through64 a
    rwa [hEq] at hValid
  by_cases ht124 : j.val<124
  · let a : Fin 60 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0550 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0550_through124 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0550_0_valid : leaf_relativeHlawka330Band0Box0550_0.Valid model_relativeHlawka330Band0Box0550 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0550_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_1_valid : leaf_relativeHlawka330Band0Box0550_1.Valid model_relativeHlawka330Band0Box0550 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0550_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_2_valid : leaf_relativeHlawka330Band0Box0550_2.Valid model_relativeHlawka330Band0Box0550 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0550_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_3_valid : leaf_relativeHlawka330Band0Box0550_3.Valid model_relativeHlawka330Band0Box0550 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0550_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_4_valid : leaf_relativeHlawka330Band0Box0550_4.Valid model_relativeHlawka330Band0Box0550 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0550_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_5_valid : leaf_relativeHlawka330Band0Box0550_5.Valid model_relativeHlawka330Band0Box0550 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0550_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_6_valid : leaf_relativeHlawka330Band0Box0550_6.Valid model_relativeHlawka330Band0Box0550 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0550_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_7_valid : leaf_relativeHlawka330Band0Box0550_7.Valid model_relativeHlawka330Band0Box0550 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0550_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_8_valid : leaf_relativeHlawka330Band0Box0550_8.Valid model_relativeHlawka330Band0Box0550 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0550_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_9_valid : leaf_relativeHlawka330Band0Box0550_9.Valid model_relativeHlawka330Band0Box0550 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0550_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_10_valid : leaf_relativeHlawka330Band0Box0550_10.Valid model_relativeHlawka330Band0Box0550 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0550_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_11_valid : leaf_relativeHlawka330Band0Box0550_11.Valid model_relativeHlawka330Band0Box0550 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0550_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_12_valid : leaf_relativeHlawka330Band0Box0550_12.Valid model_relativeHlawka330Band0Box0550 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band0Box0550_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_13_valid : leaf_relativeHlawka330Band0Box0550_13.Valid model_relativeHlawka330Band0Box0550 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band0Box0550_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_14_valid : leaf_relativeHlawka330Band0Box0550_14.Valid model_relativeHlawka330Band0Box0550 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0550_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_15_valid : leaf_relativeHlawka330Band0Box0550_15.Valid model_relativeHlawka330Band0Box0550 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0550_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_16_valid : leaf_relativeHlawka330Band0Box0550_16.Valid model_relativeHlawka330Band0Box0550 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0550_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_17_valid : leaf_relativeHlawka330Band0Box0550_17.Valid model_relativeHlawka330Band0Box0550 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0550_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0550_18_valid : leaf_relativeHlawka330Band0Box0550_18.Valid model_relativeHlawka330Band0Box0550 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0550) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0550_18 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0550 : tree_relativeHlawka330Band0Box0550.Valid model_relativeHlawka330Band0Box0550 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0550_0_valid,leaf_relativeHlawka330Band0Box0550_1_valid⟩,leaf_relativeHlawka330Band0Box0550_2_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0550_3_valid,leaf_relativeHlawka330Band0Box0550_4_valid⟩,leaf_relativeHlawka330Band0Box0550_5_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0550_6_valid,leaf_relativeHlawka330Band0Box0550_7_valid⟩,leaf_relativeHlawka330Band0Box0550_8_valid⟩,leaf_relativeHlawka330Band0Box0550_9_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0550_10_valid,leaf_relativeHlawka330Band0Box0550_11_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0550_12_valid,leaf_relativeHlawka330Band0Box0550_13_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0550_14_valid,⟨⟨⟨leaf_relativeHlawka330Band0Box0550_15_valid,leaf_relativeHlawka330Band0Box0550_16_valid⟩,leaf_relativeHlawka330Band0Box0550_17_valid⟩,leaf_relativeHlawka330Band0Box0550_18_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0550 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(533/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0550.orders model_relativeHlawka330Band0Box0550.signs := by
    simpa only [model_relativeHlawka330Band0Box0550,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0550.orders model_relativeHlawka330Band0Box0550.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0550.orders model_relativeHlawka330Band0Box0550.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0550.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0550_0_valid
    · exact cap_relativeHlawka330Band0Box0550_1_valid
    · exact cap_relativeHlawka330Band0Box0550_2_valid
    · exact cap_relativeHlawka330Band0Box0550_3_valid
    · exact cap_relativeHlawka330Band0Box0550_4_valid
    · exact cap_relativeHlawka330Band0Box0550_5_valid
    · exact cap_relativeHlawka330Band0Box0550_6_valid
    · exact cap_relativeHlawka330Band0Box0550_7_valid
    · exact cap_relativeHlawka330Band0Box0550_8_valid
    · exact cap_relativeHlawka330Band0Box0550_9_valid
    · exact cap_relativeHlawka330Band0Box0550_10_valid
  have hExtra : model_relativeHlawka330Band0Box0550.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0550.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0550,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0550.signs i (model_relativeHlawka330Band0Box0550.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0550 p (133/40 : ℝ) (533/160:ℚ) (533/373:ℚ) supportGridRelative533d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative533d160n64,support_relativeHlawka330Band0Box0550,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0550 valid_relativeHlawka330Band0Box0550
private def model_relativeHlawka330Band0Box0551 : ChartReplay 64 107 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative533d160n64 (by decide) (533/373:ℚ) 3334902628266917559687910039434772923135732741836701119056919617383831708660271604285332774438674955008070063641096945877910485217108347439735249664433220241507560917513896198909318577141118017473092894805536360241440010960696906677154221851749334082810234213591799886541017808973251975979216711257286003538976831172522580611161492087635517445445843496596948553362564686438043621001791033760460462673569481026237539447497995865254290350564909657038921620987918881622548007193740074720558027639134944864733370476271328394148997133871219602659625543777590743757482447061346044089472215699476726310964405364851659958927771058964074020326982927254472003919900165724960237813005616137055280036515706583849508944167563360101644960274268971300741870983336641124351487791948729884456078288724776441671963210292948805618424098701158810837646658770247954895076553331676182505971366392209580061131373925549936145485770166479867558146748317748227988459340849604118941657615756823540518304137492359297136980982246908732758065314294524148742875719184879229777931019254314862856887999024386127050187673225158118176453725110124848114500470581766374966670860971730121807783110498943524113103262093785989134795552910148814142110191450829759047091252356991958049863910846119856262480841871040669418038356018574940310856294203968898383958366584990729479763148759797986583340523549539070806399747149827836183829756986362501869756169381479764163869499457508346528382108584695198352759948793041636890546559803385383044947748769814100615451910751211368806469766543232239881779832293574958971054581310830519341196910372695400265197295936079991186794858466231932518184665374359929857099057427858989021895259229027028499575717089035373126047633720481985457061185717800643323436960857922248497610192105657806598278392926027357478063013256231975426792466806713868709794398115193836141797998099095293997771171032691386235470461083327332143849851819332682134143027860614008131307330164987979084988445002880642296826252651476150344163217320757640232112752378344114386591108681676290156966883214502457824845976709526072300429727710042906689417217377051912816277689138898694051128557976487569677203455352060751145609475486272493353934915006397568260178492283245666956011667700295151578504922982170447282459272884031952176484543457972676771608180073757418499079133404466669528545492497166584204625627459479895932307118647704801060716208649324659527458315843281089430296872224619126624161394467481622598559120932511006579828510573242272437774591291717252720932408681809401362195148160484160063765703880496440164920980207009084047916617953023810423109323082023925131230773024396355561232534879298276758331868410523896799342357753333502899686700006439411315529259815131073865613624314622181175548330674357280 j.val
  caps := ![cap_relativeHlawka330Band0Box0550_4,cap_relativeHlawka330Band0Box0550_1,cap_relativeHlawka330Band0Box0550_2,cap_relativeHlawka330Band0Box0550_7,cap_relativeHlawka330Band0Box0550_8,cap_relativeHlawka330Band0Box0550_9,cap_relativeHlawka330Band0Box0550_10,cap_relativeHlawka330Band0Box0550_0,cap_relativeHlawka330Band0Box0550_3]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0551_0 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3688114650168935766366854810985898572517936287239464177328823686170644402139625610642399086784635497671871639000121802690002624933671552702804350720251296810956461756754609141199943582584891510376545390616874428790721333700455623282244381561512067 (-310730186315621458207743/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0551_1 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3688086962280880828685459050125861630694518411634756896608941912049985800227816817425627925639451130582683719115498196135317689534712710670322366946421804431178783957818624618765060115400648570151538841751619737425104356017435771771854864220840067 (-621455716206603330337743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0551_2 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3688169114302448005669449117278658481607103488943793561714186903973291493880883238043323603076873427095030189140453651404162340395167358162456965746244022504868904531921464455380891426216395015809307221662949988127073763165499529780863678284226691 (-310734776621049406832589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0551_3 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3688178881901714790632662423397555926791900143054606316590619548698627045683853243047444593179803078254543910183050495202374008278992607928565966908176876655866310377823839916800965249390331427852670411172843266919494489578179919511688314304356483 (-621471190179707160217767/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0551_4 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3688046250927136295652580622608554444770626396041054617659836067449829113732693499355463340061940994465639723413312494151594040598169837125511147642793787203144122829283114428669601611896949287895728236344238828160596722771306378301207264275456129 (-7768110581302418913/1828750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0551_5 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3688113842714063157950383560028830168044327406632214712928190436551131305853185091300617343136687575507711864038535112879807420074225974526823736158130163326719249763150031859665527395002824692654276234417651285134374436952246084234092332777111681 (-621460221889785723422589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0551_6 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3686473875820614057545029065249360311770066323077158322098242765662923719436568176358984594474113150113792260959190618075963543346045535761919275442641211051322614602597006183376736009992801053706827658630495526653560485737515233783662700477485316 (-2484735563115302229441/585200000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0551_7 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3686561966542535761334371439226994928278751959535918754127617062765832950421969730222825437145625035122197563619840231018833588096843320179435280889578397842898420275487254885008864943173323640778612707958912982652426551424847400562383436849025284 (-621198735825793591207353/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0551_8 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3686649041434133875570410494449325741355650358180736931511506084273650644938674916854822666137141043425696896482640991481722292020013738988410292451258495778817042665279018735904031242317746275782311597381216330004636715343549419250400390641029380 (-621213407149184766952647/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0551_9 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3686818216253436531506608882522498076698568976749629942710747850403711864883749749260080986717337802675770542409562924880557693109860220768127729935451865841228310520368829517814903982205940595862448134049278433128167520142650944775696847952089348 (-155310477736522302966309/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0551_10 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3688043229483095879510830556525739388191408463619686051561914877416445149522086066478718052114625212024524483673615166897821850667645845126934019320381660633834480428987669483661500151422855633133327892607262705938202467829160924075835721321222405 (-62144833567349061591/14630000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0551_11 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3687762599844425265924082641145221314816866649372623569499941221283567953430968246623697798250142126318931341383387453504258645318236224578124724088770656427520394806292230300031709795885731341427559112913296863139131886998650992755349130168246401 (-310700521851437447012589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0551_12 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3688274838796913343087893541144610086172911538951551249961759541386766715520070163516356297021085747767099878594279946235134426647594606323601881171370736861337609814717753099075165464279552772374930523763914396888581987081178341823737046687224072 (-621487371144099345632589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0551_13 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3682796726330194646148384818324404096712911312682643555042856294408856889649972534262062926933647578343713593634133581145788379348667558845129237737455472262130912563859245423250699584376810637525187938574989055588917057778555810042982450997694725 (-6205642751839413381/1463000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0551 : ChartTree 107 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0551_0)
            (.leaf leaf_relativeHlawka330Band0Box0551_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0551_2)
            (.leaf leaf_relativeHlawka330Band0Box0551_3)))
        (.split 0 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0551_4)
            (.leaf leaf_relativeHlawka330Band0Box0551_5))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0551_6)
              (.leaf leaf_relativeHlawka330Band0Box0551_7))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0551_8)
              (.leaf leaf_relativeHlawka330Band0Box0551_9)))))
      (.leaf leaf_relativeHlawka330Band0Box0551_10))
    (.split 2 true
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band0Box0551_11)
        (.leaf leaf_relativeHlawka330Band0Box0551_12))
      (.leaf leaf_relativeHlawka330Band0Box0551_13))

private def supportIndex_relativeHlawka330Band0Box0551 {n : ℕ} (start : ℕ) (h : start+n≤107)
    (j : Fin n) : Fin 107 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0551_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0551.support (supportIndex_relativeHlawka330Band0Box0551 0 (by decide) j)).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0551_through107 : ∀ j : Fin 43, ((model_relativeHlawka330Band0Box0551.support (supportIndex_relativeHlawka330Band0Box0551 64 (by decide) j)).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0551 : ∀ j, ((model_relativeHlawka330Band0Box0551.support j).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0551 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0551_through64 a
    rwa [hEq] at hValid
  by_cases ht107 : j.val<107
  · let a : Fin 43 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0551 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0551_through107 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0551_0_valid : leaf_relativeHlawka330Band0Box0551_0.Valid model_relativeHlawka330Band0Box0551 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0551) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0551_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0551_1_valid : leaf_relativeHlawka330Band0Box0551_1.Valid model_relativeHlawka330Band0Box0551 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0551) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0551_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0551_2_valid : leaf_relativeHlawka330Band0Box0551_2.Valid model_relativeHlawka330Band0Box0551 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0551) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0551_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0551_3_valid : leaf_relativeHlawka330Band0Box0551_3.Valid model_relativeHlawka330Band0Box0551 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0551) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0551_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0551_4_valid : leaf_relativeHlawka330Band0Box0551_4.Valid model_relativeHlawka330Band0Box0551 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0551) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0551_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0551_5_valid : leaf_relativeHlawka330Band0Box0551_5.Valid model_relativeHlawka330Band0Box0551 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0551) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0551_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0551_6_valid : leaf_relativeHlawka330Band0Box0551_6.Valid model_relativeHlawka330Band0Box0551 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0551) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0551_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0551_7_valid : leaf_relativeHlawka330Band0Box0551_7.Valid model_relativeHlawka330Band0Box0551 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0551) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0551_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0551_8_valid : leaf_relativeHlawka330Band0Box0551_8.Valid model_relativeHlawka330Band0Box0551 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0551) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0551_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0551_9_valid : leaf_relativeHlawka330Band0Box0551_9.Valid model_relativeHlawka330Band0Box0551 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0551) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0551_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0551_10_valid : leaf_relativeHlawka330Band0Box0551_10.Valid model_relativeHlawka330Band0Box0551 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0551) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0551_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0551_11_valid : leaf_relativeHlawka330Band0Box0551_11.Valid model_relativeHlawka330Band0Box0551 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0551) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0551_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0551_12_valid : leaf_relativeHlawka330Band0Box0551_12.Valid model_relativeHlawka330Band0Box0551 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0551) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0551_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0551_13_valid : leaf_relativeHlawka330Band0Box0551_13.Valid model_relativeHlawka330Band0Box0551 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0551) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0551_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0551 : tree_relativeHlawka330Band0Box0551.Valid model_relativeHlawka330Band0Box0551 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0551_0_valid,leaf_relativeHlawka330Band0Box0551_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0551_2_valid,leaf_relativeHlawka330Band0Box0551_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0551_4_valid,leaf_relativeHlawka330Band0Box0551_5_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0551_6_valid,leaf_relativeHlawka330Band0Box0551_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0551_8_valid,leaf_relativeHlawka330Band0Box0551_9_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band0Box0551_10_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0551_11_valid,leaf_relativeHlawka330Band0Box0551_12_valid⟩,leaf_relativeHlawka330Band0Box0551_13_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0551 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(533/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0551.orders model_relativeHlawka330Band0Box0551.signs := by
    simpa only [model_relativeHlawka330Band0Box0551,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0551.orders model_relativeHlawka330Band0Box0551.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0551.orders model_relativeHlawka330Band0Box0551.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0551.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0550_4_valid
    · exact cap_relativeHlawka330Band0Box0550_1_valid
    · exact cap_relativeHlawka330Band0Box0550_2_valid
    · exact cap_relativeHlawka330Band0Box0550_7_valid
    · exact cap_relativeHlawka330Band0Box0550_8_valid
    · exact cap_relativeHlawka330Band0Box0550_9_valid
    · exact cap_relativeHlawka330Band0Box0550_10_valid
    · exact cap_relativeHlawka330Band0Box0550_0_valid
    · exact cap_relativeHlawka330Band0Box0550_3_valid
  have hExtra : model_relativeHlawka330Band0Box0551.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0551.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0551,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0551.signs i (model_relativeHlawka330Band0Box0551.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0551 p (133/40 : ℝ) (533/160:ℚ) (533/373:ℚ) supportGridRelative533d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative533d160n64,support_relativeHlawka330Band0Box0551,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0551 valid_relativeHlawka330Band0Box0551
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (133/40 : ℝ)≤p) (hb : p≤(533/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0550 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0551 p ha hb X h he ht

#print axioms solution
