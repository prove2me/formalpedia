-- Prove2me | solution 1 for Hlawka330.b3r61
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:46:32.1335+00:00
-- url     : https://prove2.me/submissions/69242ddf-c75f-4435-a2d9-20252afea9c8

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

def gridExponentsRelative557d160n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109783440286, 10109783440289), (10219910405829, 10219910405832), (10330379316632, 10330379316635),
  (10441188611996, 10441188611999), (10552336750130, 10552336750133), (10663822207784, 10663822207787), (10775643479893, 10775643479896),
  (10887799079219, 10887799079222), (11000287536018, 11000287536021), (11113107397702, 11113107397705), (11226257228518, 11226257228521),
  (11339735609234, 11339735609237), (11453541136829, 11453541136832), (11567672424198, 11567672424201), (11682128099857, 11682128099860),
  (11796906807660, 11796906807663), (11912007206525, 11912007206528), (12027427970157, 12027427970160), (12143167786791, 12143167786794),
  (12259225358934, 12259225358937), (12375599403110, 12375599403113), (12492288649620, 12492288649623), (12609291842300, 12609291842303),
  (12726607738292, 12726607738295), (12844235107810, 12844235107813), (12962172733924, 12962172733927), (13080419412340, 13080419412343),
  (13198973951186, 13198973951189), (13317835170812, 13317835170815), (13437001903578, 13437001903581), (13556472993664, 13556472993667),
  (13676247296874, 13676247296877), (13796323680444, 13796323680447), (13916701022864, 13916701022867), (14037378213692, 14037378213695),
  (14158354153380, 14158354153383), (14279627753098, 14279627753101), (14401197934570, 14401197934573), (14523063629906, 14523063629909),
  (14645223781439, 14645223781442), (14767677341570, 14767677341573), (14890423272610, 14890423272613), (15013460546630, 15013460546633),
  (15136788145313, 15136788145316), (15260405059808, 15260405059811), (15384310290587, 15384310290590), (15508502847307, 15508502847310),
  (15632981748673, 15632981748676), (15757746022306, 15757746022309), (15882794704607, 15882794704610), (16008126840634, 16008126840637),
  (16133741483976, 16133741483979), (16259637696625, 16259637696628), (16385814548861, 16385814548864), (16512271119129, 16512271119132),
  (16639006493928, 16639006493931), (16766019767691, 16766019767694), (16893310042679, 16893310042682), (17020876428868, 17020876428871),
  (17148718043845, 17148718043848), (17276834012699, 17276834012702), (17405223467921, 17405223467924), (17533885549299, 17533885549302),
  (17662819403824, 17662819403827), (17792024185589, 17792024185592), (17921499055691, 17921499055694), (18051243182144, 18051243182147),
  (18181255739781, 18181255739784), (18311535910164, 18311535910167), (18442082881498, 18442082881501), (18572895848543, 18572895848546),
  (18703974012527, 18703974012530), (18835316581061, 18835316581064), (18966922768061, 18966922768064), (19098791793662, 19098791793665),
  (19230922884141, 19230922884144), (19363315271836, 19363315271839), (19495968195076, 19495968195079), (19628880898095, 19628880898098),
  (19762052630966, 19762052630969), (19895482649527, 19895482649530), (20029170215304, 20029170215307), (20163114595448, 20163114595451),
  (20297315062660, 20297315062663), (20431770895124, 20431770895127), (20566481376443, 20566481376446), (20701445795571, 20701445795574),
  (20836663446748, 20836663446751), (20972133629437, 20972133629440), (21107855648260, 21107855648263), (21243828812941, 21243828812944),
  (21380052438240, 21380052438243), (21516525843895, 21516525843898), (21653248354566, 21653248354569), (21790219299776, 21790219299779),
  (21927438013851, 21927438013854), (22064903835871, 22064903835874), (22202616109608, 22202616109611), (22340574183476, 22340574183479),
  (22478777410479, 22478777410482), (22617225148155, 22617225148158), (22755916758527, 22755916758530), (22894851608051, 22894851608054),
  (23034029067567, 23034029067570), (23173448512250, 23173448512253), (23313109321562, 23313109321565), (23453010879202, 23453010879205),
  (23593152573061, 23593152573064), (23733533795178, 23733533795181), (23874153941689, 23874153941692), (24015012412786, 24015012412789),
  (24156108612675, 24156108612678), (24297441949527, 24297441949530), (24439011835439, 24439011835442), (24580817686390, 24580817686393),
  (24722858922203, 24722858922206), (24865134966498, 24865134966501), (25007645246657, 25007645246660), (25150389193782, 25150389193785),
  (25293366242657, 25293366242660), (25436575831708, 25436575831711), (25580017402965, 25580017402968), (25723690402026, 25723690402029),
  (25867594278019, 25867594278022), (26011728483566, 26011728483569), (26156092474747, 26156092474750), (26300685711065, 26300685711068),
  (26445507655408, 26445507655411)
]

def supportGridRelative557d160n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative557d160n128[i.val]!⟩

theorem supportGridValidRelative557d160n128 : supportGridRelative557d160n128.Valid (557/397:ℚ) (557/397:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1113/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2205329395817/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (377274812329/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12205329395817/10000000000000 : ℝ) ^ (1113/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12205329395817/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1113/320:ℚ)) ⟨12205329395817, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13714428645133/10000000000000 : ℝ) ^ (1113/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13714428645133/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1113/320:ℚ)) ⟨13714428645133, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1113/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1079073383/853300000:ℚ),(4489149981/2133250000:ℚ),(727283/1000000:ℚ),(2205329395817/10000000000000:ℚ),(377274812329/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0610_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(83089/50000000:ℚ),(83089/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0610_0_valid : cap_relativeHlawka330Band3Box0610_0.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0610_0) (p:=(1113/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(11562723/16000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0610_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000277/2500000000000:ℚ),(3729/12500000:ℚ),(83089/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0610_1_valid : cap_relativeHlawka330Band3Box0610_1.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0610_1) (p:=(1113/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(648515239/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(648515239/10000000000000:ℚ),(11562723/16000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0610_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998295678427/10000000000000:ℚ),(75631/25000000:ℚ),(16617/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0610_2_valid : cap_relativeHlawka330Band3Box0610_2.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0610_2) (p:=(1113/320:ℚ)) (caps:=![⟨(648515239/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(648515239/10000000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(11562723/16000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0610_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996213433103/2000000000000:ℚ),(41523/25000000:ℚ),(336161/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0610_3_valid : cap_relativeHlawka330Band3Box0610_3.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0610_3) (p:=(1113/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(16106088767/2000000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(16106088767/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0610_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996213433103/2000000000000:ℚ),(336161/20000000:ℚ),(41523/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0610_4_valid : cap_relativeHlawka330Band3Box0610_4.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0610_4) (p:=(1113/320:ℚ)) (caps:=![⟨(11562723/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(11562723/16000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0610_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000006013/5000000000000:ℚ),(83089/50000000:ℚ),(923491/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0610_5_valid : cap_relativeHlawka330Band3Box0610_5.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0610_5) (p:=(1113/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(16106088767/2000000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(16106088767/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0610_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000006013/5000000000000:ℚ),(923491/100000000:ℚ),(83089/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0610_6_valid : cap_relativeHlawka330Band3Box0610_6.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0610_6) (p:=(1113/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(11562723/16000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0610_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9981067165127/10000000000000:ℚ),(336161/20000000:ℚ),(461509/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0610_7_valid : cap_relativeHlawka330Band3Box0610_7.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0610_7) (p:=(1113/320:ℚ)) (caps:=![⟨(11562723/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(16106088767/2000000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(16106088767/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0610_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981067165127/10000000000000:ℚ),(461509/50000000:ℚ),(336161/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0610_8_valid : cap_relativeHlawka330Band3Box0610_8.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0610_8) (p:=(1113/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(16106088767/2000000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(16106088767/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0610_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000006013/5000000000000:ℚ),(923491/100000000:ℚ),(923491/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0610_9_valid : cap_relativeHlawka330Band3Box0610_9.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0610_9) (p:=(1113/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(16106088767/2000000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(16106088767/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0610 : ChartReplay 128 67 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative557d160n128 (by decide) (557/397:ℚ) 1948110530076416901334602502473973487949321879217108213221266068484913882234053035124172456308428892956580326618866461571263746139709429172023310902418891454666407114796538546782858415318240819717381650757848863410026725512819271970566374630300782136283212135182930687591996516718758005929803453167387676869838322432021418469898079747534666336613815039440123557248309492378076545910350098146434281266079035941289286389823274472963780917165976873367402523544295590218226795638139797010729029896462073474533269379057321876484501432944020373112436759411502124645202968858558819929680670232810236653995583859698924533333449136822440043406427974386291540110243767783614805468854022919407438987539721499284300751579538286834616904809083177401243342633322380088856412998947707352495281043651848943594190497525671902439983845076803935432043327687070680587911674230262783497389952609790836576030723182263194119735851530770099707358468847088847828100473091919240732858762583758727383201917726672408702271922038175436315998878590973707052101525060936433144709491635303664036254265469089533054684437192286448898003191116324430668284657936059980980970123715090516574215843067530444146662456727485644225301013233309230780791964367778076591240261430115344036855790982501298357250838810104647616849268003517711894768793814824719035812719823838575219967317957111854720099128989173289566380249192532456976390584277217469301261912584999060043697329741632249452783046553445915187086569107534040217739583496892586040234263650039437087363140190113661876721561767784568651835104032592080090961514994125246316667931743990922929283255782522958093994535251607759485063355716947026585897050564333702343185019296697145457554118343365600697776457038513380033030120 j.val
  caps := ![cap_relativeHlawka330Band3Box0610_0,cap_relativeHlawka330Band3Box0610_1,cap_relativeHlawka330Band3Box0610_2,cap_relativeHlawka330Band3Box0610_3,cap_relativeHlawka330Band3Box0610_4,cap_relativeHlawka330Band3Box0610_5,cap_relativeHlawka330Band3Box0610_6,cap_relativeHlawka330Band3Box0610_7,cap_relativeHlawka330Band3Box0610_8,cap_relativeHlawka330Band3Box0610_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0610_0 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3981858632273013608601156476296047063428171425909945381500820696760026060925228732342076426021024542496964752214982334344447891309980617080950578023867216721399009526575091748975811323782436318909787103114784925486606701964755166620829900966084864 (-611465992004615098848487/133328125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0610_1 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3983012120629106925894244402553327374071814379551354708156134240933201131042396784864422459520212739811816146658764685041733528630818698433620790485864874683404590934487545552031409769763890488303714522771218061879252106427690020985773527366779136 (-195725799476435818393581/42665000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0610_2 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3978461851951951026735150759286437777872591518377327325788136868474812474952752326053500222436917642524178928896683147814636693494824127913599569197680908900779490196589494528148032889443217092851799168288425747390564249972638142124320349419880704 (-4887555053746592302070979/1066625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0610_3 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3983016887217549801194908425177826185781801272425437141136412660994349109289009709571354247275715178099604381417035945090950832917433065019271605043043966026529040688691791611660481676007236216797699452421006091410373556709941937960951359637176576 (-2446575402733933404326619/533312500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0610_4 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3982809162939806240837218552763701096098151979562776935214897327811666089410411957440276721643602863720835943708104213970145938244430850649554839137784338396541737058585446425537289632193163890098048941990234158223605504682676370069528412943265922 (-2446447839809603135729631/533312500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0610_5 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3983028061351110644169502146289382962280290360590734593159500739686588070679915387288887798873243075664674248815324751504185034641683033534941082484885431740029601640322533629497072053509251700327192703101703419161382124223293558311812035046686981 (-2446582310786098595267131/533312500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0610_6 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3980919874819202538655369731633481533244066901136293581063812865287282156249927911415037668808833385804839315489903163312899567813604942517413790401775966720692218458469439664027332994781152591760288623892219721510578822684721475461887231478612229 (-391245975101762440161/85330000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0610_7 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3982684736748611304261658393944017226036709505524170632954445598240637349117267677481210366264782331255285733914004923014021176008016383207795057205623639036033170353377561016441961920914824334274024262699144459259039670291123051194511464647749760 (-4892742834673193740729549/1066625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0610_8 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3977944195237735758707421849744673351971521704944649176562289635084890089300974173490940235941366324346452070210881543606493137548364440017232219225865975206198356112791590600167837382313359532149676716317004342635106765975606981524337285537910912 (-2443459490442182000506573/533312500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0610_9 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3982606778282995590079735908502842256183747813255811359463696193681608805246842048458524184666897089265548569496128938178868365817410460791737129731795859452771720433525904864481988266376011573830599795817598627022897898783091115591638061979279488 (-1223161752423808926667779/266656250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0610_10 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3980802142689372684312686597089033977017798662389307388095625018811135150568358869715722519544831905379009859235220994791484714913450541308371047713833410200426972133154519985679736638273012496522138537246980065324497760065756432013350138115260544 (-4890429987647941100251311/1066625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0610_11 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3980821287183935673604615503608385060521320708628424866843096266206133395818550232912678585842518037825573446210110146372725593561695137157934041174933087537937204191981966088921999317757771257166532195250666287137695554483191905782726222438875399 (-4890453601360095982982787/1066625000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0610 : ChartTree 67 10 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band3Box0610_0)
                (.leaf leaf_relativeHlawka330Band3Box0610_1))
              (.leaf leaf_relativeHlawka330Band3Box0610_2))
            (.leaf leaf_relativeHlawka330Band3Box0610_3))
          (.leaf leaf_relativeHlawka330Band3Box0610_4))
        (.leaf leaf_relativeHlawka330Band3Box0610_5))
      (.leaf leaf_relativeHlawka330Band3Box0610_6))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0610_7)
            (.leaf leaf_relativeHlawka330Band3Box0610_8))
          (.leaf leaf_relativeHlawka330Band3Box0610_9))
        (.leaf leaf_relativeHlawka330Band3Box0610_10))
      (.leaf leaf_relativeHlawka330Band3Box0610_11))

private def supportIndex_relativeHlawka330Band3Box0610 {n : ℕ} (start : ℕ) (h : start+n≤67)
    (j : Fin n) : Fin 67 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0610_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0610.support (supportIndex_relativeHlawka330Band3Box0610 0 (by decide) j)).witness).Valid supportGridRelative557d160n128 (557/397:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0610_through67 : ∀ j : Fin 3, ((model_relativeHlawka330Band3Box0610.support (supportIndex_relativeHlawka330Band3Box0610 64 (by decide) j)).witness).Valid supportGridRelative557d160n128 (557/397:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0610 : ∀ j, ((model_relativeHlawka330Band3Box0610.support j).witness).Valid supportGridRelative557d160n128 (557/397:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0610 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0610_through64 a
    rwa [hEq] at hValid
  by_cases ht67 : j.val<67
  · let a : Fin 3 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0610 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0610_through67 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0610_0_valid : leaf_relativeHlawka330Band3Box0610_0.Valid model_relativeHlawka330Band3Box0610 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0610) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0610_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0610_1_valid : leaf_relativeHlawka330Band3Box0610_1.Valid model_relativeHlawka330Band3Box0610 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0610) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0610_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0610_2_valid : leaf_relativeHlawka330Band3Box0610_2.Valid model_relativeHlawka330Band3Box0610 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0610) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0610_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0610_3_valid : leaf_relativeHlawka330Band3Box0610_3.Valid model_relativeHlawka330Band3Box0610 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0610) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0610_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0610_4_valid : leaf_relativeHlawka330Band3Box0610_4.Valid model_relativeHlawka330Band3Box0610 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0610) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0610_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0610_5_valid : leaf_relativeHlawka330Band3Box0610_5.Valid model_relativeHlawka330Band3Box0610 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0610) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0610_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0610_6_valid : leaf_relativeHlawka330Band3Box0610_6.Valid model_relativeHlawka330Band3Box0610 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0610) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0610_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0610_7_valid : leaf_relativeHlawka330Band3Box0610_7.Valid model_relativeHlawka330Band3Box0610 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0610) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0610_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0610_8_valid : leaf_relativeHlawka330Band3Box0610_8.Valid model_relativeHlawka330Band3Box0610 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0610) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0610_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0610_9_valid : leaf_relativeHlawka330Band3Box0610_9.Valid model_relativeHlawka330Band3Box0610 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0610) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0610_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0610_10_valid : leaf_relativeHlawka330Band3Box0610_10.Valid model_relativeHlawka330Band3Box0610 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0610) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0610_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0610_11_valid : leaf_relativeHlawka330Band3Box0610_11.Valid model_relativeHlawka330Band3Box0610 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0610) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0610_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0610 : tree_relativeHlawka330Band3Box0610.Valid model_relativeHlawka330Band3Box0610 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0610_0_valid,leaf_relativeHlawka330Band3Box0610_1_valid⟩,leaf_relativeHlawka330Band3Box0610_2_valid⟩,leaf_relativeHlawka330Band3Box0610_3_valid⟩,leaf_relativeHlawka330Band3Box0610_4_valid⟩,leaf_relativeHlawka330Band3Box0610_5_valid⟩,leaf_relativeHlawka330Band3Box0610_6_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0610_7_valid,leaf_relativeHlawka330Band3Box0610_8_valid⟩,leaf_relativeHlawka330Band3Box0610_9_valid⟩,leaf_relativeHlawka330Band3Box0610_10_valid⟩,leaf_relativeHlawka330Band3Box0610_11_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0610 (p : ℝ) (hpa : (1113/320 : ℝ)≤p) (hpb : p≤(557/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1079073383/853300000 : ℝ) (4489149981/2133250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0610.orders model_relativeHlawka330Band3Box0610.signs := by
    simpa only [model_relativeHlawka330Band3Box0610,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0610.orders model_relativeHlawka330Band3Box0610.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0610.orders model_relativeHlawka330Band3Box0610.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0610.caps j).Valid (1113/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0610_0_valid
    · exact cap_relativeHlawka330Band3Box0610_1_valid
    · exact cap_relativeHlawka330Band3Box0610_2_valid
    · exact cap_relativeHlawka330Band3Box0610_3_valid
    · exact cap_relativeHlawka330Band3Box0610_4_valid
    · exact cap_relativeHlawka330Band3Box0610_5_valid
    · exact cap_relativeHlawka330Band3Box0610_6_valid
    · exact cap_relativeHlawka330Band3Box0610_7_valid
    · exact cap_relativeHlawka330Band3Box0610_8_valid
    · exact cap_relativeHlawka330Band3Box0610_9_valid
  have hExtra : model_relativeHlawka330Band3Box0610.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0610.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0610,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0610.signs i (model_relativeHlawka330Band3Box0610.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0610 p (1113/320 : ℝ) (557/160:ℚ) (557/397:ℚ) supportGridRelative557d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative557d160n128,support_relativeHlawka330Band3Box0610,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0610 valid_relativeHlawka330Band3Box0610
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1113/320 : ℝ)≤p) (hb : p≤(557/160 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1079073383/853300000 : ℝ) (4489149981/2133250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0610 p ha hb X h he ht

#print axioms solution
