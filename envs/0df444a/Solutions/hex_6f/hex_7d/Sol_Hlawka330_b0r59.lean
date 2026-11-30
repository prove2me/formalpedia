-- Prove2me | solution 1 for Hlawka330.b0r59
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:33:20.997139+00:00
-- url     : https://prove2.me/submissions/efa4e2bd-8206-4126-b58d-4c7fbed0625f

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

def gridExponentsRelative267d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223838349296, 10223838349299), (10449154829856, 10449154829859), (10675936584281, 10675936584284),
  (10904171057878, 10904171057881), (11133845987178, 11133845987181), (11364949389037, 11364949389040), (11597469550306, 11597469550309),
  (11831395018019, 11831395018022), (12066714590068, 12066714590071), (12303417306333, 12303417306336), (12541492440254, 12541492440257),
  (12780929490788, 12780929490791), (13021718174758, 13021718174761), (13263848419553, 13263848419556), (13507310356167, 13507310356170),
  (13752094312547, 13752094312550), (13998190807244, 13998190807247), (14245590543344, 14245590543347), (14494284402666, 14494284402669),
  (14744263440204, 14744263440207), (14995518878811, 14995518878814), (15248042104108, 15248042104111), (15501824659604, 15501824659607),
  (15756858242010, 15756858242013), (16013134696757, 16013134696760), (16270646013682, 16270646013685), (16529384322894, 16529384322897),
  (16789341890797, 16789341890800), (17050511116271, 17050511116274), (17312884526999, 17312884527002), (17576454775935, 17576454775938),
  (17841214637903, 17841214637906), (18107157006327, 18107157006330), (18374274890073, 18374274890076), (18642561410418, 18642561410421),
  (18912009798121, 18912009798124), (19182613390598, 19182613390601), (19454365629205, 19454365629208), (19727260056606, 19727260056609),
  (20001290314240, 20001290314243), (20276450139874, 20276450139877), (20552733365236, 20552733365239), (20830133913731, 20830133913734),
  (21108645798234, 21108645798237), (21388263118950, 21388263118953), (21668980061358, 21668980061361), (21950790894202, 21950790894205),
  (22233689967567, 22233689967570), (22517671711002, 22517671711005), (22802730631709, 22802730631712), (23088861312786, 23088861312789),
  (23376058411532, 23376058411535), (23664316657790, 23664316657793), (23953630852354, 23953630852357), (24243995865422, 24243995865425),
  (24535406635087, 24535406635090), (24827858165882, 24827858165885), (25121345527368, 25121345527371), (25415863852753, 25415863852756),
  (25711408337566, 25711408337569), (26007974238360, 26007974238363), (26305556871450, 26305556871453), (26604151611697, 26604151611700),
  (26903753891316, 26903753891319)
]

def supportGridRelative267d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative267d80n64[i.val]!⟩

theorem supportGridValidRelative267d80n64 : supportGridRelative267d80n64.Valid (267/187:ℚ) (267/187:ℚ) := by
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
private def cap_relativeHlawka330Band0Box0590_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(119493/50000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_0_valid : cap_relativeHlawka330Band0Box0590_0.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_0) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0590_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_1_valid : cap_relativeHlawka330Band0Box0590_1.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_1) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0590_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(298231/25000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_2_valid : cap_relativeHlawka330Band0Box0590_2.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_2) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0590_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_3_valid : cap_relativeHlawka330Band0Box0590_3.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_3) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0590_4 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9985980005889/10000000000000:ℚ),(680293/50000000:ℚ),(238821/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_4_valid : cap_relativeHlawka330Band0Box0590_4.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_4) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(19129306863/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19129306863/5000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0590_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005889/10000000000000:ℚ),(119493/50000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_5_valid : cap_relativeHlawka330Band0Box0590_5.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_5) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0590_6 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1991286567193/2000000000000:ℚ),(587287/20000000:ℚ),(4767/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_6_valid : cap_relativeHlawka330Band0Box0590_6.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_6) (p:=(133/40:ℚ)) (caps:=![⟨(19129306863/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19129306863/5000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0590_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(238821/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_7_valid : cap_relativeHlawka330Band0Box0590_7.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_7) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0590_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(249649500213/250000000000:ℚ),(680293/50000000:ℚ),(47677/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_8_valid : cap_relativeHlawka330Band0Box0590_8.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_8) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(991519039/10000000000000:ℚ)⟩,⟨(19129306863/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19129306863/5000000000000:ℚ),(991519039/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0590_9 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2489108209497/2500000000000:ℚ),(587287/20000000:ℚ),(47583/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_9_valid : cap_relativeHlawka330Band0Box0590_9.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_9) (p:=(133/40:ℚ)) (caps:=![⟨(19129306863/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19129306863/5000000000000:ℚ),(991519039/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(991519039/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0590_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(47677/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_10_valid : cap_relativeHlawka330Band0Box0590_10.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_10) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(991519039/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(991519039/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0590_11 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(998359188977/1000000000000:ℚ),(340123/25000000:ℚ),(107491/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_11_valid : cap_relativeHlawka330Band0Box0590_11.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_11) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(991519039/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(19129306863/5000000000000:ℚ),(991519039/10000000000000:ℚ)⟩,⟨(19129306863/5000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0590_12 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9954052066101/10000000000000:ℚ),(367029/12500000:ℚ),(107279/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_12_valid : cap_relativeHlawka330Band0Box0590_12.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_12) (p:=(133/40:ℚ)) (caps:=![⟨(19129306863/5000000000000:ℚ),(991519039/10000000000000:ℚ)⟩,⟨(19129306863/5000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(991519039/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0590_13 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9973743516101/10000000000000:ℚ),(1074181/50000000:ℚ),(107491/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_13_valid : cap_relativeHlawka330Band0Box0590_13.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_13) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(991519039/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(991519039/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0590_14 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2488074228493/2500000000000:ℚ),(2147027/100000000:ℚ),(2147027/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_14_valid : cap_relativeHlawka330Band0Box0590_14.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_14) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0590_15 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(298231/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_15_valid : cap_relativeHlawka330Band0Box0590_15.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_15) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0590_16 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(238821/100000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0590_16_valid : cap_relativeHlawka330Band0Box0590_16.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0590_16) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0590 : ChartReplay 64 120 17 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative267d80n64 (by decide) (267/187:ℚ) 11873018062363338850659026984168937454899345806737320202153119451042020960143269460482939533326834398159631642923806402444810138416678468962837972976775342589612482142428140137861117605862451557745820248617443870870018428057499225716731513432608992365731227868128449334810253685301189453366141687182126909630806749697016930443491438966224021828356025659157892461819407977847060168152450288184476847056106018972045055713456114587322186671775853593669394069568799931677630297782989345473021829414042291782716151738646174879651265827064614076183062692826605508525252862815992511403308555345649472752005526963757971945248662921003913436393726783676415658531725257140089349179585080656795676897506611487798953741224088828423291784710687439305932306538312333857900258379958167659555934585612594065811185890660429999619507776679198510237862172185227761411481268849714044550479552854722337242861837463584627292674572011289429408372166367180796051887604163032249587439477961437219240810698905397567357220271190391481262487060696050292478126342445916892562467333389743750604471809939485349702482488849122157995845856597683522498340034370430941736130352483641560823786412958779660932703540354087680950131567039540542497746765385315278653254446715048997419678672487269358010182988928972312650733102040748292481236844704107702806531862216750487208551012024675226216779563730603853382122037788945459788837926590866743293507568167662895983480561483227444309448750317779765494380531715602295049178663047916978090666790337443921053856802426282888414397137267860290692649624777070250213654157018994089919197973824218693517432204134026196574172589618776782614144754285598908483248464762821246243401367709470779343393797886243252315266941749626334240860518918060249776608551615777957809511722074965392800422619282319030105762638976455955493718714759219044067767008494794025374957014451256313290546554306086848097866169380055992080550919722381521214510019714327296077972049855289512757949624683808539219282819762425390513914415064689277504786905183358481860347912446315101499145371685002656353282002357571908246927966418751211268059120038667835374443668664002795780821440013699546579358525289586435446353730943912940484444120840477981137056079213333395482720409850873997785141644007603248527633655411525059251654456628136008716855929627994577776852108797991775101027237002427476440595514997007915517313569396734139568492019564536564884044585930654466400248264192719509054769943501092541547203119057116388662187817876204245253620531245701529695784161359815424096560033383557471274985254955799922987046734956003675055214660363588370260854191682130136926279644265168705022253446532494507134206225672597447877374929480234143769346706409713261590082845830015068678955863911467548903092673762749509040859294630593082587175528817771070648282840567301683689162116830563865681417426163422924909656350127718937515231683886076349690116275945934689562112561993022986273005063767736607793808205618313636626016623715932176426061753723884457680721414506591963012057480006769947784888252170740500726867990454535841195129246056690614984015570829 j.val
  caps := ![cap_relativeHlawka330Band0Box0590_0,cap_relativeHlawka330Band0Box0590_1,cap_relativeHlawka330Band0Box0590_2,cap_relativeHlawka330Band0Box0590_3,cap_relativeHlawka330Band0Box0590_4,cap_relativeHlawka330Band0Box0590_5,cap_relativeHlawka330Band0Box0590_6,cap_relativeHlawka330Band0Box0590_7,cap_relativeHlawka330Band0Box0590_8,cap_relativeHlawka330Band0Box0590_9,cap_relativeHlawka330Band0Box0590_10,cap_relativeHlawka330Band0Box0590_11,cap_relativeHlawka330Band0Box0590_12,cap_relativeHlawka330Band0Box0590_13,cap_relativeHlawka330Band0Box0590_14,cap_relativeHlawka330Band0Box0590_15,cap_relativeHlawka330Band0Box0590_16]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0590_0 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3688237643778904863457448007687614412720577333663689223734214094666699287864944874861851266094915311431421059585705852551024397264099042945998329396480272918650005803333509823814160376418000453868696406818757795326216442905317723752457226137227393 (-310740546923202919652589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_1 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3668746646887626395312881973277645403828620464611758524247245319535993064660337376460376126072558983509144572154927101501430138597388403728472836750872283982884093684519134239604988114252508537975402665736187137378150073229505279577008239260332161 (-618196794615230394002589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_2 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3687203320133867468022659036830365359091793277540434557608302203855731708266834229610364225596318487924868023927425128289991026679132115175397334740850420799579159254602292286229504064215156409141701316539572702462866553362515614121120182724698241 (-621306806072008760912589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_3 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3687916511161940293547706084015827765053961972309197307543962557700416666509291338935876523214723387663643165013444505666235387613589750858564789480088612232448291345331618075841070768154222497387118189094442224010686980416002869590836484599124228 (-31071349134044512863/7315000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_4 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3687032426217093125533850091415350705714861202384853807824428354171966612166252329342209827561866968500992786875744850442131935549586660264809196304887504594119879628674591375559251194761815244771496096009659571305681456889093345899244476343890048 (-621278006553088592122257/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_5 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3679469908066814747089568822038248658517452175629510681778686143683778347053214242918343209207133904499800800085544691152499357242299263095588645047333600866999742208118394384024842297884457086749172236508712751824521405506128405654930030578569479 (-620003706568952958152589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_6 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3687872596035635985473185546662668514310275639841862482311783618975334581604219135944656822894743773106682600379487988512402191731495684556241003741606047885043281568287827944223892624832519025273393802498358088960977927532315682151833280023040131 (-15535489490274203403669/3657500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_7 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3687417165440484401462820801748298796915661346006476483857583024594707801526740226214209864651634024299107084965422152516732934771188457309171067185563190088087770800858291075749097512443333042516747614647735845527349250345638287994330693175386240 (-621342847527549585877743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_8 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3687120516939014631811272308178718610761384477642589309649629608160490353443014141995119820787420432432071369673477170729474691938445420381778123100236003422397239184270567192328121813671283857433825544540746406473320773642677903394343729999532163 (-621292856454613915087743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_9 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3688170963634575879080929447908995950389070868991186070309615577145566185142994631294530733229096862516659590180511442153271733376870487699579991252036005104947412266979637657068980340612314185510178136449393613942677176796666106836875079264178443 (-62146985546781905954199/14630000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_10 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3687770544158495288604199792359384858887857579721726586442371913109802391172788882256618884300082809417303065001825177651695786173626557838234232873701708270059554661581913410131699863540416594041880234689985121443044881587839903136091731925913728 (-62140239051046398381/14630000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_11 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3687527526288734698179262725358174710562429610447185105506400464649075164880129873384371767231206963748803497329410330344581059219336160295235686297020614889574414962602176425013719679708742501005448160490258291538494256208744349860564947740856589 (-124272286138337974393017/29260000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_12 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3682777243225523287541917748996610075291898332223863945031855729690376952310807390294613112342317104472350414025883687296879948005599390504482656176885959535885822049432877109955876832621393707866168158639461421688519126144829015520156883451318535 (-620560995617143449692589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_13 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3687582693689393642712159606662830286229308302399604037752599566167987498467905252113427926737856328529875838825036069060741858084400848183952428670555844831981303097843250874640850800527943832152580103823567720355232894334050805740050558572523650 (-155342681901892454738691/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_14 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3688061879085963073431533713421011816401133076847424817431022986476584187130259409478806975769494360552296614032278834329634523654372315852148916407403540480449163600052850454712757749443811923272726666019897405825524930503770310530663486459273346 (-621451482219536265577353/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_15 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3687405835025334487159504684618744775809318511981611825787077393486128464380156893370854922041624290755261380942597714629498241068938785223618783438515835227881063020511134404979763353039454258700517396620264678376121594046670740379818016264884495 (-310670466075173431202589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_16 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3687016511542020963281290504828373424333341056720020575391360539065334271693816085897949220150588686592376140451670395507244795578513029597582246194114063089708503092927802394610941949111140018781548441145492538797424422847772266354080925550317831 (-6212753310133160751/1463000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_17 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3687694851775909844285633998207842877739419116533814614994025030991057697914586071191665382482833861596049944525468313699268606563841469404810641856958614877666500765885758051718609092603295860204753143080249093089570243198735708568761451534291207 (-621389639755862648547411/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_18 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3688262101847469256060051723372016265324969386607156230137432072026767442193605465759073349525552105305438880209762411392337901772845410290147186317861220320001480166385927134049757820316082669799836066310187076209737361818544047929017577142296706 (-621485224137776277872589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0590_19 : ReplayLeaf 120 17 := (decodeReplayLeaf 16 3685485941760361399313897209089005759337069143971210808318040319702883260642507025852479338973478006898746748456208252352475915953973343293259808408921175158409925711094220468484759035166456553111393891961142827175730333006344536549184194647101711 (-310508709931572315677589/73150000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0590 : ChartTree 120 17 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band0Box0590_0)
        (.leaf leaf_relativeHlawka330Band0Box0590_1))
      (.leaf leaf_relativeHlawka330Band0Box0590_2))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band0Box0590_3)
                (.leaf leaf_relativeHlawka330Band0Box0590_4))
              (.leaf leaf_relativeHlawka330Band0Box0590_5))
            (.split 2 false
              (.split 0 true
                (.split 1 false
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band0Box0590_6)
                    (.leaf leaf_relativeHlawka330Band0Box0590_7))
                  (.leaf leaf_relativeHlawka330Band0Box0590_8))
                (.split 1 false
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band0Box0590_9)
                    (.leaf leaf_relativeHlawka330Band0Box0590_10))
                  (.leaf leaf_relativeHlawka330Band0Box0590_11)))
              (.leaf leaf_relativeHlawka330Band0Box0590_12)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0590_13)
            (.leaf leaf_relativeHlawka330Band0Box0590_14)))
        (.leaf leaf_relativeHlawka330Band0Box0590_15))
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0590_16)
            (.leaf leaf_relativeHlawka330Band0Box0590_17))
          (.leaf leaf_relativeHlawka330Band0Box0590_18))
        (.leaf leaf_relativeHlawka330Band0Box0590_19)))

private def supportIndex_relativeHlawka330Band0Box0590 {n : ℕ} (start : ℕ) (h : start+n≤120)
    (j : Fin n) : Fin 120 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0590_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0590.support (supportIndex_relativeHlawka330Band0Box0590 0 (by decide) j)).witness).Valid supportGridRelative267d80n64 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0590_through120 : ∀ j : Fin 56, ((model_relativeHlawka330Band0Box0590.support (supportIndex_relativeHlawka330Band0Box0590 64 (by decide) j)).witness).Valid supportGridRelative267d80n64 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0590 : ∀ j, ((model_relativeHlawka330Band0Box0590.support j).witness).Valid supportGridRelative267d80n64 (267/187:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0590 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0590_through64 a
    rwa [hEq] at hValid
  by_cases ht120 : j.val<120
  · let a : Fin 56 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0590 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0590_through120 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0590_0_valid : leaf_relativeHlawka330Band0Box0590_0.Valid model_relativeHlawka330Band0Box0590 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band0Box0590_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_1_valid : leaf_relativeHlawka330Band0Box0590_1.Valid model_relativeHlawka330Band0Box0590 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0590_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_2_valid : leaf_relativeHlawka330Band0Box0590_2.Valid model_relativeHlawka330Band0Box0590 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0590_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_3_valid : leaf_relativeHlawka330Band0Box0590_3.Valid model_relativeHlawka330Band0Box0590 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0590_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_4_valid : leaf_relativeHlawka330Band0Box0590_4.Valid model_relativeHlawka330Band0Box0590 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0590_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_5_valid : leaf_relativeHlawka330Band0Box0590_5.Valid model_relativeHlawka330Band0Box0590 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0590_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_6_valid : leaf_relativeHlawka330Band0Box0590_6.Valid model_relativeHlawka330Band0Box0590 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0590_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_7_valid : leaf_relativeHlawka330Band0Box0590_7.Valid model_relativeHlawka330Band0Box0590 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0590_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_8_valid : leaf_relativeHlawka330Band0Box0590_8.Valid model_relativeHlawka330Band0Box0590 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0590_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_9_valid : leaf_relativeHlawka330Band0Box0590_9.Valid model_relativeHlawka330Band0Box0590 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0590_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_10_valid : leaf_relativeHlawka330Band0Box0590_10.Valid model_relativeHlawka330Band0Box0590 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0590_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_11_valid : leaf_relativeHlawka330Band0Box0590_11.Valid model_relativeHlawka330Band0Box0590 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0590_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_12_valid : leaf_relativeHlawka330Band0Box0590_12.Valid model_relativeHlawka330Band0Box0590 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0590_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_13_valid : leaf_relativeHlawka330Band0Box0590_13.Valid model_relativeHlawka330Band0Box0590 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0590_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_14_valid : leaf_relativeHlawka330Band0Box0590_14.Valid model_relativeHlawka330Band0Box0590 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0590_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_15_valid : leaf_relativeHlawka330Band0Box0590_15.Valid model_relativeHlawka330Band0Box0590 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0590_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_16_valid : leaf_relativeHlawka330Band0Box0590_16.Valid model_relativeHlawka330Band0Box0590 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0590_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_17_valid : leaf_relativeHlawka330Band0Box0590_17.Valid model_relativeHlawka330Band0Box0590 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0590_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_18_valid : leaf_relativeHlawka330Band0Box0590_18.Valid model_relativeHlawka330Band0Box0590 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0590_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0590_19_valid : leaf_relativeHlawka330Band0Box0590_19.Valid model_relativeHlawka330Band0Box0590 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0590) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0590_19 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0590 : tree_relativeHlawka330Band0Box0590.Valid model_relativeHlawka330Band0Box0590 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band0Box0590_0_valid,leaf_relativeHlawka330Band0Box0590_1_valid⟩,leaf_relativeHlawka330Band0Box0590_2_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0590_3_valid,leaf_relativeHlawka330Band0Box0590_4_valid⟩,leaf_relativeHlawka330Band0Box0590_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0590_6_valid,leaf_relativeHlawka330Band0Box0590_7_valid⟩,leaf_relativeHlawka330Band0Box0590_8_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0590_9_valid,leaf_relativeHlawka330Band0Box0590_10_valid⟩,leaf_relativeHlawka330Band0Box0590_11_valid⟩⟩,leaf_relativeHlawka330Band0Box0590_12_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0590_13_valid,leaf_relativeHlawka330Band0Box0590_14_valid⟩⟩,leaf_relativeHlawka330Band0Box0590_15_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0590_16_valid,leaf_relativeHlawka330Band0Box0590_17_valid⟩,leaf_relativeHlawka330Band0Box0590_18_valid⟩,leaf_relativeHlawka330Band0Box0590_19_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0590 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(267/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0590.orders model_relativeHlawka330Band0Box0590.signs := by
    simpa only [model_relativeHlawka330Band0Box0590,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0590.orders model_relativeHlawka330Band0Box0590.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0590.orders model_relativeHlawka330Band0Box0590.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0590.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0590_0_valid
    · exact cap_relativeHlawka330Band0Box0590_1_valid
    · exact cap_relativeHlawka330Band0Box0590_2_valid
    · exact cap_relativeHlawka330Band0Box0590_3_valid
    · exact cap_relativeHlawka330Band0Box0590_4_valid
    · exact cap_relativeHlawka330Band0Box0590_5_valid
    · exact cap_relativeHlawka330Band0Box0590_6_valid
    · exact cap_relativeHlawka330Band0Box0590_7_valid
    · exact cap_relativeHlawka330Band0Box0590_8_valid
    · exact cap_relativeHlawka330Band0Box0590_9_valid
    · exact cap_relativeHlawka330Band0Box0590_10_valid
    · exact cap_relativeHlawka330Band0Box0590_11_valid
    · exact cap_relativeHlawka330Band0Box0590_12_valid
    · exact cap_relativeHlawka330Band0Box0590_13_valid
    · exact cap_relativeHlawka330Band0Box0590_14_valid
    · exact cap_relativeHlawka330Band0Box0590_15_valid
    · exact cap_relativeHlawka330Band0Box0590_16_valid
  have hExtra : model_relativeHlawka330Band0Box0590.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0590.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0590,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0590.signs i (model_relativeHlawka330Band0Box0590.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0590 p (133/40 : ℝ) (267/80:ℚ) (267/187:ℚ) supportGridRelative267d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative267d80n64,support_relativeHlawka330Band0Box0590,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0590 valid_relativeHlawka330Band0Box0590
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (133/40 : ℝ)≤p) (hb : p≤(267/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0590 p ha hb X h he ht

#print axioms solution
