-- Prove2me | solution 1 for Hlawka330.b3r60
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:45:32.890413+00:00
-- url     : https://prove2.me/submissions/35267854-a373-4a0b-8d6e-d4352bfeb73b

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
private def cap_relativeHlawka330Band3Box0600_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(83089/50000000:ℚ),(83089/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0600_0_valid : cap_relativeHlawka330Band3Box0600_0.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0600_0) (p:=(1113/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(11562723/16000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0600_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996213433103/2000000000000:ℚ),(41523/25000000:ℚ),(336161/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0600_1_valid : cap_relativeHlawka330Band3Box0600_1.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0600_1) (p:=(1113/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(16106088767/2000000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(16106088767/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0600_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000006013/5000000000000:ℚ),(83089/50000000:ℚ),(923491/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0600_2_valid : cap_relativeHlawka330Band3Box0600_2.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0600_2) (p:=(1113/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(16106088767/2000000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(16106088767/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0600_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996213433103/2000000000000:ℚ),(336161/20000000:ℚ),(41523/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0600_3_valid : cap_relativeHlawka330Band3Box0600_3.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0600_3) (p:=(1113/320:ℚ)) (caps:=![⟨(11562723/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(11562723/16000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0600_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000006013/5000000000000:ℚ),(923491/100000000:ℚ),(83089/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0600_4_valid : cap_relativeHlawka330Band3Box0600_4.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0600_4) (p:=(1113/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(11562723/16000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0600_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9981067165127/10000000000000:ℚ),(336161/20000000:ℚ),(461509/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0600_5_valid : cap_relativeHlawka330Band3Box0600_5.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0600_5) (p:=(1113/320:ℚ)) (caps:=![⟨(11562723/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(16106088767/2000000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(16106088767/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0600_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000006013/5000000000000:ℚ),(923491/100000000:ℚ),(923491/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0600_6_valid : cap_relativeHlawka330Band3Box0600_6.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0600_6) (p:=(1113/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(16106088767/2000000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(16106088767/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0600_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981067165127/10000000000000:ℚ),(461509/50000000:ℚ),(336161/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0600_7_valid : cap_relativeHlawka330Band3Box0600_7.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0600_7) (p:=(1113/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(16106088767/2000000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(16106088767/2000000000000:ℚ),(16106088767/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0600 : ChartReplay 128 55 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative557d160n128 (by decide) (557/397:ℚ) 20089190442141359556117206018311758550452407969085109911482575594259815485583980438747038469206519203722784278576556451139936361831930342166060270230973845926956340641141075472632928326669401584093675909336853187227278571802639787515475724465912411721605788981645868408312661413293762285331121877369763687678158650457827206152745882519719482278169404185644217085870601477421672775221742930692697361131463671084822188748567580598349030047351275330668060477848247439904181349927911404937404407485922855145349674117907226913773920442529710196353826922296530841493633251242875880924694752423857784787056687162666651724520969234877538606556311762631988088824484520833342487762099622694501446341986198218327721761995466979279203186966608597701059636095273946463369079575680409619691665680705348585046683117431553216079277319403872856866624562579137525611438588449281841317322183101434131980287335481024720192695146228536880625801954736471701221942709085707091695124366606235347418012187865375119162217423121307924357221927499857427107614888964928292970408718126671195869516637535903268976070468396878900515673045936108864672915277573152764356534080495104002414473994080007887768532556610027781969201986321440358451340787909411980020521909874569406296889315782261855910232848948492527533269467097553409751446213958771278121712742939337337527895570009357549586114124309744044492608010433365731183869964709320799312079561066992522384 j.val
  caps := ![cap_relativeHlawka330Band3Box0600_0,cap_relativeHlawka330Band3Box0600_1,cap_relativeHlawka330Band3Box0600_2,cap_relativeHlawka330Band3Box0600_3,cap_relativeHlawka330Band3Box0600_4,cap_relativeHlawka330Band3Box0600_5,cap_relativeHlawka330Band3Box0600_6,cap_relativeHlawka330Band3Box0600_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0600_0 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3982757303499432362993810716448048996206932232979850860294005832850083948749210024513100432970748182755884890684330962703446468886817611332451117646293122393462872973561958471114241145618266927668137193371514419761927019666621735857670524002779392 (-2446415956905288393575587/533312500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0600_1 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3976958214697337150939388733162742413409155004605258028809908891366927330198942806048640298774683480542879255577644034817351202533464483418135778985526626835110950568508681608942379506812424406035359286140577949877403918188718940740548674958803200 (-4885707770763245521125587/1066625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0600_2 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3980773725487238512062670891024694677472873709342654652973254913095855420133944607116729974107184301843515812509241897301012292916789713585748149755501215894590813765472629836529586273267982640551005691516626500146233466581554886540436024044339330 (-4890395185704598580990151/1066625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0600_3 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3982383738409602453000871315792319837906118748224239162883876669522824305420765373386096932696211512572264376109312666355629004260948763357853732510158716976136274173546284262507902186461093182837145230878100929400715224059628427257286778179739776 (-2446186531974279512748381/533312500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0600_4 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3976806100618086883694470690341380268020519105991018321465840897543015864855439701745092526298923115847195364625454505700312954473501016104600188207396011130986699589648647655646181090889313422836569454576583041711237029074952132109069643266949248 (-977104164753542431061461/213325000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0600_5 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3982664289907479181815997355436488715445879462608204182858253746356696604651227505982049797878812232636886736618083474367068736891867810795715478976068674647361802668241562495764953110230086974444401983939757591864439122919699094792563453388013828 (-4892717672246501243054549/1066625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0600_6 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3982937808733884278577820157706520510497604538080411762627097740264587052570311342136524898173985515835600960068522435115187661026188899949163718054971843301205031515737473581936440766621299735524451853195251691852964232845350223895875870052946050 (-4893053689887962634542049/1066625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0600_7 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3982643869113279290181640318898823612113529713300048906313041465659146386134703878894627194181219817128531438051224414447859946461054890237611568662822341080336702065320660041408338820646114546543466802237294471266152582042758825303246216752160898 (-2446346299257126231498381/533312500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0600_8 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3979473853376798058002207652961803462927418054692699197647241104370395613822618770781530328221358886153022207018449485336273917522998450193143976556744448820426175018863706279308135548278396289536023267251239539249985714314660335422450232861950082 (-2444399097113905528467131/533312500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0600_9 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3979860572166973569789606297508714032179173331026502054318973667712814685885236812409728809340576894156704737445722945172020416180071847952345765332514694649535352239278084740087357345700664060222404108847725202976062116884852967171907256873255042 (-4889273265026162694401311/1066625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0600_10 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3980872860108065284300799176321113866226792550090617940163832803298490946593230311032800474903711509282060980999983894605967105890117953145977601247407022869033227225206303388306135720902879635081768368513778460980857130526229833215982636198961282 (-4890516883137014634476311/1066625000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0600 : ChartTree 55 8 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 1 true
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band3Box0600_0)
              (.leaf leaf_relativeHlawka330Band3Box0600_1))
            (.leaf leaf_relativeHlawka330Band3Box0600_2))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0600_3)
            (.leaf leaf_relativeHlawka330Band3Box0600_4)))
        (.leaf leaf_relativeHlawka330Band3Box0600_5))
      (.leaf leaf_relativeHlawka330Band3Box0600_6))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0600_7)
          (.leaf leaf_relativeHlawka330Band3Box0600_8))
        (.leaf leaf_relativeHlawka330Band3Box0600_9))
      (.leaf leaf_relativeHlawka330Band3Box0600_10))

private theorem support_relativeHlawka330Band3Box0600 : ∀ j, ((model_relativeHlawka330Band3Box0600.support j).witness).Valid supportGridRelative557d160n128 (557/397:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0600_0_valid : leaf_relativeHlawka330Band3Box0600_0.Valid model_relativeHlawka330Band3Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0600_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0600_1_valid : leaf_relativeHlawka330Band3Box0600_1.Valid model_relativeHlawka330Band3Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0600_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0600_2_valid : leaf_relativeHlawka330Band3Box0600_2.Valid model_relativeHlawka330Band3Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0600_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0600_3_valid : leaf_relativeHlawka330Band3Box0600_3.Valid model_relativeHlawka330Band3Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0600_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0600_4_valid : leaf_relativeHlawka330Band3Box0600_4.Valid model_relativeHlawka330Band3Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0600_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0600_5_valid : leaf_relativeHlawka330Band3Box0600_5.Valid model_relativeHlawka330Band3Box0600 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0600) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0600_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0600_6_valid : leaf_relativeHlawka330Band3Box0600_6.Valid model_relativeHlawka330Band3Box0600 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0600) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0600_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0600_7_valid : leaf_relativeHlawka330Band3Box0600_7.Valid model_relativeHlawka330Band3Box0600 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0600) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0600_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0600_8_valid : leaf_relativeHlawka330Band3Box0600_8.Valid model_relativeHlawka330Band3Box0600 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0600) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0600_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0600_9_valid : leaf_relativeHlawka330Band3Box0600_9.Valid model_relativeHlawka330Band3Box0600 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0600) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0600_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0600_10_valid : leaf_relativeHlawka330Band3Box0600_10.Valid model_relativeHlawka330Band3Box0600 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0600) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0600_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0600 : tree_relativeHlawka330Band3Box0600.Valid model_relativeHlawka330Band3Box0600 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0600_0_valid,leaf_relativeHlawka330Band3Box0600_1_valid⟩,leaf_relativeHlawka330Band3Box0600_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0600_3_valid,leaf_relativeHlawka330Band3Box0600_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0600_5_valid⟩,leaf_relativeHlawka330Band3Box0600_6_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0600_7_valid,leaf_relativeHlawka330Band3Box0600_8_valid⟩,leaf_relativeHlawka330Band3Box0600_9_valid⟩,leaf_relativeHlawka330Band3Box0600_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0600 (p : ℝ) (hpa : (1113/320 : ℝ)≤p) (hpb : p≤(557/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1079073383/853300000 : ℝ) (4489149981/2133250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0600.orders model_relativeHlawka330Band3Box0600.signs := by
    simpa only [model_relativeHlawka330Band3Box0600,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0600.orders model_relativeHlawka330Band3Box0600.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0600.orders model_relativeHlawka330Band3Box0600.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0600.caps j).Valid (1113/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0600_0_valid
    · exact cap_relativeHlawka330Band3Box0600_1_valid
    · exact cap_relativeHlawka330Band3Box0600_2_valid
    · exact cap_relativeHlawka330Band3Box0600_3_valid
    · exact cap_relativeHlawka330Band3Box0600_4_valid
    · exact cap_relativeHlawka330Band3Box0600_5_valid
    · exact cap_relativeHlawka330Band3Box0600_6_valid
    · exact cap_relativeHlawka330Band3Box0600_7_valid
  have hExtra : model_relativeHlawka330Band3Box0600.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0600.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0600,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0600.signs i (model_relativeHlawka330Band3Box0600.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0600 p (1113/320 : ℝ) (557/160:ℚ) (557/397:ℚ) supportGridRelative557d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative557d160n128,support_relativeHlawka330Band3Box0600,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0600 valid_relativeHlawka330Band3Box0600
private def cap_relativeHlawka330Band3Box0601_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000277/2500000000000:ℚ),(3729/12500000:ℚ),(83089/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0601_0_valid : cap_relativeHlawka330Band3Box0601_0.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0601_0) (p:=(1113/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(648515239/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(648515239/10000000000000:ℚ),(11562723/16000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0601_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998295678427/10000000000000:ℚ),(75631/25000000:ℚ),(16617/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0601_2_valid : cap_relativeHlawka330Band3Box0601_2.Valid (1113/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0601_2) (p:=(1113/320:ℚ)) (caps:=![⟨(648515239/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(648515239/10000000000000:ℚ),(11562723/16000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11562723/16000000000:ℚ),(11562723/16000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0601 : ChartReplay 128 104 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative557d160n128 (by decide) (557/397:ℚ) 5215060117513805012952333651191522969620493475274793894274567805008259456490616416614696574390212346075641819454500528950486290485279297010007630709341601505102465469008389118713671035051572758990627774980885538786919863438031253056336806565564831812236010238375138396744440531431039814590365082021256170785378118752460520256997454632917383119840548752809106995279784797364946309651544811956646194424778123491642555938927160192251063166273975461270975587249535561797493193468408055701413671545932244468910873883643299797438005492107261443788364512046108607772201500917933797616432804939095622857017844564133661753780608200678376337244652125228038118767598901659702575672624813009066268814108953554117344212272643704716912083269501013305660439017281629718866681482576381534019506113011341813096918226855267827563639671940692102936582870688913633945972162184554499099733049972856512319792636374973632851227723802437877490820505760487946630515957240467032468027168788888403929985011594055042147853089135207222198053950035115912928113055133036704481882005884225923581098107195071557296394358306521532682191402501948579239358918114553899446044942553000704304998469653133300977544703482724567993183485610228892214724803428667838374191713497455154639114523428462276501449749205906918737224469176116295400440886497713193644237041705474448588307077629517346719821132167269145822786929041284309032994231925726812045690520247247530880858886429088013416358107694646978840142024854104050330545166974385939594131900882269289066908441879391215309485832173201797838724119309918793949633951743821027880521768047578480289382076605170663702704302672808902714955180795728553784195398512745183671815348995490057902922087573104242671997352617662856979405358186149347522726161639927253807780665687424261149204733707051123494860859230732149490347899817647858320813786227571254148277605677249832830688353661233579019766168498475484768270076280418213519912613182496205860623345658510918418491029191583492458444771675178664093858468929361144304635601376961103501931409326535884390284950783731114589068513591745776149672113815591113058520018340072823595273602010025403319591238686872971277220626782584211035794157472722170312885000256405618080340877397410724549513124052700120093966727710745980167686605231158352455338118511983732947790510206794562369011108811115941079771792379039021549418190334631672877035160907496102685777211228637078384245530915787861834328963733293495871730833225122872818657468114586006579741962637659141854588902392222789070422373091869506446646534886152458735226287164645558428168090134887091173989976438139172090799242669628962121982371769407054600815519206688253393379818105652766313241009477 j.val
  caps := ![cap_relativeHlawka330Band3Box0601_0,cap_relativeHlawka330Band3Box0600_0,cap_relativeHlawka330Band3Box0601_2,cap_relativeHlawka330Band3Box0600_1,cap_relativeHlawka330Band3Box0600_3,cap_relativeHlawka330Band3Box0600_4,cap_relativeHlawka330Band3Box0600_5,cap_relativeHlawka330Band3Box0600_7,cap_relativeHlawka330Band3Box0600_2,cap_relativeHlawka330Band3Box0600_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0601_0 : ReplayLeaf 104 10 := (decodeReplayLeaf 16 3982664836893038739694976222786072188351299082168684894082129661390757495603923480525726027946296483036006717274603451080609933275539854156504860069585687589297039803131843493206430805690850429042398925556232620234464162071350377625439596482470017 (-4892718380318989102099809/1066625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0601_1 : ReplayLeaf 104 10 := (decodeReplayLeaf 16 3981976129980461061576009198018851268093026185730422707245049843827118807775086993345750923547844311690234259771998921908970976657062065847566516171467346427910671490220630375026315160084189292780233730594176075630705014173308772186866756653826306 (-978374454041224583414909/213325000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0601_2 : ReplayLeaf 104 10 := (decodeReplayLeaf 16 3982818383553514233517727950152498697388942638641607276850911117075718973816099354370468333967316621880498010036550196775629602238468011481401078131174812572803466746829014902863389114046898421421890407847035851546365217427132805502058479763734786 (-4892907001240746269538747/1066625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0601_3 : ReplayLeaf 104 10 := (decodeReplayLeaf 16 3982970471585833144916907343442032626236649901049874486750439768292783203540854878905169257141963573986797652717287813220650161448150870623328295529849059471765916524736961045516893298310985503092085397302394928408822345493302076511847853020037378 (-2446546910917432625580399/533312500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0601_4 : ReplayLeaf 104 10 := (decodeReplayLeaf 16 3979501228701675927434440581173054107213850770616588988621987064814335697992043390943948793705884302425491952067859834767333012057275366736563875126370789339031135068509268707528672067464095191516685346089214665435779658586008974825021733215289601 (-1222207955316666820939473/266656250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0601_5 : ReplayLeaf 104 10 := (decodeReplayLeaf 16 3982264625792408868191125228368357598550021328169805989898717437524071385836612314439767143529878358547644235521098088621884418047016936676210180680330275438268413332052399609829396272224681703747352464967476461712570366418345448334306663217381633 (-4892226705072598615786913/1066625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0601_6 : ReplayLeaf 104 10 := (decodeReplayLeaf 16 3979166916337433685692961732482864693871641688521765993874915597532007129084451909129318609177600699038017769752721824212924982714864518943877635817251106864334403476074298786864375805459652162899749515881639951711714963216031642698549766658081025 (-1222105299037649628129277/266656250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0601_7 : ReplayLeaf 104 10 := (decodeReplayLeaf 16 3982441614691125627627741165882754971875438041835427300319003581056129792601570188334791751057666989684666463107457443805897567946025024338642087183889483462363683934109552367069210810910465757205934842196623237669841667743921993983804429864927360 (-4892444180779278769036913/1066625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0601_8 : ReplayLeaf 104 10 := (decodeReplayLeaf 16 3981913148500388149710529572049171662740612730492050341912195092399007491633525949572154725526868848938464845225772224359804958171930021453842955716126255155477918033796284729985134809949534203083299827478981026697551179763721280763963610635878528 (-978358984614123275836461/213325000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0601_9 : ReplayLeaf 104 10 := (decodeReplayLeaf 16 3980688343646179603933094618917851967641191904174416295117621253837181934072120884302702390836184557234732771291640242571300591692405664595621142635604231999019686054333462566970417773336226728223233629420055390178269801042173703403521733392482564 (-4890290184043238508604067/1066625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0601_10 : ReplayLeaf 104 10 := (decodeReplayLeaf 16 3982472037506975760376213724687393883837327736995257941565457037329231499263480005438875328568100946951952365186244454650077425515153304617348700886445712056924460905421708694671228100145648443407288999235822331951463822005002723268617108555972865 (-4892481491608701883745451/1066625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0601_11 : ReplayLeaf 104 10 := (decodeReplayLeaf 16 3982489514997930191232486483883445918547687413229838030112731793814547978047765646801553167744224483860062393318681344812232352800829994631917601654496839617112437926896070692273934422995339083306790240026432178829902286880229655585067776767574276 (-152890716429731817040113/33332031250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0601_12 : ReplayLeaf 104 10 := (decodeReplayLeaf 16 3983029754401650716520521166276146925758219965548236592918669557880464549823922197456674042877359353953650796946553512504621041355727394934895762977166390397896360444232555775047726003126033077990204247184598766542267036983217013151534477189480578 (-4893166684262244983111913/1066625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0601_13 : ReplayLeaf 104 10 := (decodeReplayLeaf 16 3982175467146300889744931960418163963618118582952108574362554091870569877084301743586653208837054331308081521343072925543067778156087855059909970329682923229945094084818205686958754989382248624840532379227116909473960122445066702895211983139778690 (-4892117288798654676026311/1066625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0601_14 : ReplayLeaf 104 10 := (decodeReplayLeaf 16 3981195347165461168312667402847878417814554783657106691758411427287472640794969400138276533613327821444803206942536813270181489860436567241016200315959959113442597811269218013891039182674317581079455022135356528597211894427248786117465565518581890 (-2445456556366518295767049/533312500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0601_15 : ReplayLeaf 104 10 := (decodeReplayLeaf 16 3981909554023857596376121998940738316223227459041757972184093144221608642588166183535455971744564896012360473483160810733518714810832635359669137004490425578908188093696051125220921159352589472874793220090587784824550570988892149604170408308654345 (-4891790460544463488617049/1066625000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0601 : ChartTree 104 10 :=
  .split 2 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band3Box0601_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0601_1)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka330Band3Box0601_2)
                    (.leaf leaf_relativeHlawka330Band3Box0601_3))))
              (.leaf leaf_relativeHlawka330Band3Box0601_4))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0601_5)
              (.leaf leaf_relativeHlawka330Band3Box0601_6)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0601_7)
              (.leaf leaf_relativeHlawka330Band3Box0601_8))
            (.leaf leaf_relativeHlawka330Band3Box0601_9)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0601_10)
          (.leaf leaf_relativeHlawka330Band3Box0601_11)))
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0601_12)
          (.leaf leaf_relativeHlawka330Band3Box0601_13))
        (.leaf leaf_relativeHlawka330Band3Box0601_14)))
    (.leaf leaf_relativeHlawka330Band3Box0601_15)

private def supportIndex_relativeHlawka330Band3Box0601 {n : ℕ} (start : ℕ) (h : start+n≤104)
    (j : Fin n) : Fin 104 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0601_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0601.support (supportIndex_relativeHlawka330Band3Box0601 0 (by decide) j)).witness).Valid supportGridRelative557d160n128 (557/397:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0601_through104 : ∀ j : Fin 40, ((model_relativeHlawka330Band3Box0601.support (supportIndex_relativeHlawka330Band3Box0601 64 (by decide) j)).witness).Valid supportGridRelative557d160n128 (557/397:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0601 : ∀ j, ((model_relativeHlawka330Band3Box0601.support j).witness).Valid supportGridRelative557d160n128 (557/397:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0601 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0601_through64 a
    rwa [hEq] at hValid
  by_cases ht104 : j.val<104
  · let a : Fin 40 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0601 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0601_through104 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0601_0_valid : leaf_relativeHlawka330Band3Box0601_0.Valid model_relativeHlawka330Band3Box0601 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0601) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0601_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0601_1_valid : leaf_relativeHlawka330Band3Box0601_1.Valid model_relativeHlawka330Band3Box0601 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0601) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0601_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0601_2_valid : leaf_relativeHlawka330Band3Box0601_2.Valid model_relativeHlawka330Band3Box0601 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0601) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0601_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0601_3_valid : leaf_relativeHlawka330Band3Box0601_3.Valid model_relativeHlawka330Band3Box0601 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0601) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0601_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0601_4_valid : leaf_relativeHlawka330Band3Box0601_4.Valid model_relativeHlawka330Band3Box0601 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0601) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0601_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0601_5_valid : leaf_relativeHlawka330Band3Box0601_5.Valid model_relativeHlawka330Band3Box0601 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0601) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0601_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0601_6_valid : leaf_relativeHlawka330Band3Box0601_6.Valid model_relativeHlawka330Band3Box0601 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0601) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0601_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0601_7_valid : leaf_relativeHlawka330Band3Box0601_7.Valid model_relativeHlawka330Band3Box0601 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0601) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0601_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0601_8_valid : leaf_relativeHlawka330Band3Box0601_8.Valid model_relativeHlawka330Band3Box0601 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0601) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0601_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0601_9_valid : leaf_relativeHlawka330Band3Box0601_9.Valid model_relativeHlawka330Band3Box0601 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0601) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0601_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0601_10_valid : leaf_relativeHlawka330Band3Box0601_10.Valid model_relativeHlawka330Band3Box0601 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0601) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0601_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0601_11_valid : leaf_relativeHlawka330Band3Box0601_11.Valid model_relativeHlawka330Band3Box0601 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0601) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0601_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0601_12_valid : leaf_relativeHlawka330Band3Box0601_12.Valid model_relativeHlawka330Band3Box0601 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0601) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0601_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0601_13_valid : leaf_relativeHlawka330Band3Box0601_13.Valid model_relativeHlawka330Band3Box0601 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0601) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0601_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0601_14_valid : leaf_relativeHlawka330Band3Box0601_14.Valid model_relativeHlawka330Band3Box0601 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0601) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0601_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0601_15_valid : leaf_relativeHlawka330Band3Box0601_15.Valid model_relativeHlawka330Band3Box0601 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0601) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band3Box0601_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0601 : tree_relativeHlawka330Band3Box0601.Valid model_relativeHlawka330Band3Box0601 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0601_0_valid,⟨leaf_relativeHlawka330Band3Box0601_1_valid,⟨leaf_relativeHlawka330Band3Box0601_2_valid,leaf_relativeHlawka330Band3Box0601_3_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0601_4_valid⟩,⟨leaf_relativeHlawka330Band3Box0601_5_valid,leaf_relativeHlawka330Band3Box0601_6_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0601_7_valid,leaf_relativeHlawka330Band3Box0601_8_valid⟩,leaf_relativeHlawka330Band3Box0601_9_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0601_10_valid,leaf_relativeHlawka330Band3Box0601_11_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0601_12_valid,leaf_relativeHlawka330Band3Box0601_13_valid⟩,leaf_relativeHlawka330Band3Box0601_14_valid⟩⟩,leaf_relativeHlawka330Band3Box0601_15_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0601 (p : ℝ) (hpa : (1113/320 : ℝ)≤p) (hpb : p≤(557/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1079073383/853300000 : ℝ) (4489149981/2133250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0601.orders model_relativeHlawka330Band3Box0601.signs := by
    simpa only [model_relativeHlawka330Band3Box0601,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0601.orders model_relativeHlawka330Band3Box0601.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0601.orders model_relativeHlawka330Band3Box0601.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0601.caps j).Valid (1113/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0601_0_valid
    · exact cap_relativeHlawka330Band3Box0600_0_valid
    · exact cap_relativeHlawka330Band3Box0601_2_valid
    · exact cap_relativeHlawka330Band3Box0600_1_valid
    · exact cap_relativeHlawka330Band3Box0600_3_valid
    · exact cap_relativeHlawka330Band3Box0600_4_valid
    · exact cap_relativeHlawka330Band3Box0600_5_valid
    · exact cap_relativeHlawka330Band3Box0600_7_valid
    · exact cap_relativeHlawka330Band3Box0600_2_valid
    · exact cap_relativeHlawka330Band3Box0600_6_valid
  have hExtra : model_relativeHlawka330Band3Box0601.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0601.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0601,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0601.signs i (model_relativeHlawka330Band3Box0601.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0601 p (1113/320 : ℝ) (557/160:ℚ) (557/397:ℚ) supportGridRelative557d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative557d160n128,support_relativeHlawka330Band3Box0601,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0601 valid_relativeHlawka330Band3Box0601
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1113/320 : ℝ)≤p) (hb : p≤(557/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1079073383/853300000 : ℝ) (4489149981/2133250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0600 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0601 p ha hb X h he ht

#print axioms solution
