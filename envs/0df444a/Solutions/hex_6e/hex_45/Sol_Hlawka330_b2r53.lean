-- Prove2me | solution 1 for Hlawka330.b2r53
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:15:21.892842+00:00
-- url     : https://prove2.me/submissions/dee3fd83-ed54-4df6-8321-17105e581c61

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

def gridExponentsRelative549d160n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110435556179, 10110435556182), (10221223796235, 10221223796238), (10332363120519, 10332363120522),
  (10443851948815, 10443851948818), (10555688719957, 10555688719960), (10667871891456, 10667871891459), (10780399939139, 10780399939142),
  (10893271356798, 10893271356801), (11006484655846, 11006484655849), (11120038364985, 11120038364988), (11233931029881, 11233931029884),
  (11348161212847, 11348161212850), (11462727492535, 11462727492538), (11577628463636, 11577628463639), (11692862736586, 11692862736589),
  (11808428937282, 11808428937285), (11924325706801, 11924325706804), (12040551701134, 12040551701137), (12157105590915, 12157105590918),
  (12273986061166, 12273986061169), (12391191811045, 12391191811048), (12508721553599, 12508721553602), (12626574015526, 12626574015529),
  (12744747936936, 12744747936939), (12863242071129, 12863242071132), (12982055184365, 12982055184368), (13101186055651, 13101186055654),
  (13220633476524, 13220633476527), (13340396250845, 13340396250848), (13460473194594, 13460473194597), (13580863135675, 13580863135678),
  (13701564913714, 13701564913717), (13822577379879, 13822577379882), (13943899396685, 13943899396688), (14065529837818, 14065529837821),
  (14187467587955, 14187467587958), (14309711542593, 14309711542596), (14432260607875, 14432260607878), (14555113700426, 14555113700429),
  (14678269747192, 14678269747195), (14801727685277, 14801727685280), (14925486461789, 14925486461792), (15049545033690, 15049545033693),
  (15173902367642, 15173902367645), (15298557439863, 15298557439866), (15423509235986, 15423509235989), (15548756750914, 15548756750917),
  (15674298988688, 15674298988691), (15800134962349, 15800134962352), (15926263693805, 15926263693808), (16052684213707, 16052684213710),
  (16179395561317, 16179395561320), (16306396784388, 16306396784391), (16433686939039, 16433686939042), (16561265089640, 16561265089643),
  (16689130308692, 16689130308695), (16817281676711, 16817281676714), (16945718282121, 16945718282124), (17074439221139, 17074439221142),
  (17203443597670, 17203443597673), (17332730523199, 17332730523202), (17462299116689, 17462299116692), (17592148504475, 17592148504478),
  (17722277820171, 17722277820174), (17852686204564, 17852686204567), (17983372805523, 17983372805526), (18114336777904, 18114336777907),
  (18245577283453, 18245577283456), (18377093490720, 18377093490723), (18508884574966, 18508884574969), (18640949718076, 18640949718079),
  (18773288108475, 18773288108478), (18905898941040, 18905898941043), (19038781417019, 19038781417022), (19171934743948, 19171934743951),
  (19305358135571, 19305358135574), (19439050811761, 19439050811764), (19573011998446, 19573011998449), (19707240927525, 19707240927528),
  (19841736836801, 19841736836804), (19976498969904, 19976498969907), (20111526576219, 20111526576222), (20246818910815, 20246818910818),
  (20382375234376, 20382375234379), (20518194813131, 20518194813134), (20654276918787, 20654276918790), (20790620828463, 20790620828466),
  (20927225824627, 20927225824630), (21064091195027, 21064091195030), (21201216232631, 21201216232634), (21338600235565, 21338600235568),
  (21476242507051, 21476242507054), (21614142355348, 21614142355351), (21752299093691, 21752299093694), (21890712040236, 21890712040239),
  (22029380518000, 22029380518003), (22168303854807, 22168303854810), (22307481383230, 22307481383233), (22446912440539, 22446912440542),
  (22586596368646, 22586596368649), (22726532514054, 22726532514057), (22866720227801, 22866720227804), (23007158865414, 23007158865417),
  (23147847786856, 23147847786859), (23288786356477, 23288786356480), (23429973942964, 23429973942967), (23571409919293, 23571409919296),
  (23713093662686, 23713093662689), (23855024554559, 23855024554562), (23997201980477, 23997201980480), (24139625330113, 24139625330116),
  (24282293997198, 24282293997201), (24425207379480, 24425207379483), (24568364878683, 24568364878686), (24711765900459, 24711765900462),
  (24855409854350, 24855409854353), (24999296153746, 24999296153749), (25143424215844, 25143424215847), (25287793461609, 25287793461612),
  (25432403315730, 25432403315733), (25577253206590, 25577253206593), (25722342566217, 25722342566220), (25867670830254, 25867670830257),
  (26013237437918, 26013237437921), (26159041831965, 26159041831968), (26305083458653, 26305083458656), (26451361767706, 26451361767709),
  (26597876212279, 26597876212282)
]

def supportGridRelative549d160n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative549d160n128[i.val]!⟩

theorem supportGridValidRelative549d160n128 : supportGridRelative549d160n128.Valid (549/389:ℚ) (549/389:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2193/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (448397271133/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1537783145473/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2448397271133/2000000000000 : ℝ) ^ (2193/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2448397271133/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(2193/640:ℚ)) ⟨2448397271133, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6889884750569/5000000000000 : ℝ) ^ (2193/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6889884750569/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(2193/640:ℚ)) ⟨6889884750569, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2193/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(9104429/7310000:ℚ),(1559970909/731000000:ℚ),(361943/500000:ℚ),(448397271133/2000000000000:ℚ),(1537783145473/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0530_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002837/5000000000000:ℚ),(46941/25000000:ℚ),(46941/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0530_0_valid : cap_relativeHlawka330Band2Box0530_0.Valid (2193/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0530_0) (p:=(2193/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4022311687/5000000000000:ℚ)⟩,⟨(4022311687/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4022311687/5000000000000:ℚ),(4022311687/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0530_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002837/5000000000000:ℚ),(6987/20000000:ℚ),(46941/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0530_1_valid : cap_relativeHlawka330Band2Box0530_1.Valid (2193/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0530_1) (p:=(2193/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4022311687/5000000000000:ℚ)⟩,⟨(93522829/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93522829/1250000000000:ℚ),(4022311687/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0530_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4999044815337/5000000000000:ℚ),(170297/50000000:ℚ),(37551/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0530_2_valid : cap_relativeHlawka330Band2Box0530_2.Valid (2193/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0530_2) (p:=(2193/640:ℚ)) (caps:=![⟨(93522829/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93522829/1250000000000:ℚ),(4022311687/5000000000000:ℚ)⟩,⟨(4022311687/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4022311687/5000000000000:ℚ),(4022311687/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0530_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4989763904497/5000000000000:ℚ),(91277/5000000:ℚ),(93829/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0530_3_valid : cap_relativeHlawka330Band2Box0530_3.Valid (2193/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0530_3) (p:=(2193/640:ℚ)) (caps:=![⟨(4022311687/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4022311687/5000000000000:ℚ),(4022311687/5000000000000:ℚ)⟩,⟨(86497550897/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(86497550897/10000000000000:ℚ),(4022311687/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0530_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989763904497/5000000000000:ℚ),(93829/50000000:ℚ),(91277/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0530_4_valid : cap_relativeHlawka330Band2Box0530_4.Valid (2193/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0530_4) (p:=(2193/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4022311687/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(86497550897/10000000000000:ℚ)⟩,⟨(4022311687/5000000000000:ℚ),(4022311687/5000000000000:ℚ)⟩,⟨(4022311687/5000000000000:ℚ),(86497550897/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0530_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000004497/5000000000000:ℚ),(251663/25000000:ℚ),(46941/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0530_5_valid : cap_relativeHlawka330Band2Box0530_5.Valid (2193/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0530_5) (p:=(2193/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4022311687/5000000000000:ℚ)⟩,⟨(86497550897/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(86497550897/10000000000000:ℚ),(4022311687/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0530_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989763904497/5000000000000:ℚ),(91277/5000000:ℚ),(503041/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0530_6_valid : cap_relativeHlawka330Band2Box0530_6.Valid (2193/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0530_6) (p:=(2193/640:ℚ)) (caps:=![⟨(4022311687/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4022311687/5000000000000:ℚ),(86497550897/10000000000000:ℚ)⟩,⟨(86497550897/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(86497550897/10000000000000:ℚ),(86497550897/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0530_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004497/5000000000000:ℚ),(251663/25000000:ℚ),(251663/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0530_7_valid : cap_relativeHlawka330Band2Box0530_7.Valid (2193/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0530_7) (p:=(2193/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(86497550897/10000000000000:ℚ)⟩,⟨(86497550897/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(86497550897/10000000000000:ℚ),(86497550897/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0530_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989763904497/5000000000000:ℚ),(503041/50000000:ℚ),(91277/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0530_8_valid : cap_relativeHlawka330Band2Box0530_8.Valid (2193/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0530_8) (p:=(2193/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4022311687/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(86497550897/10000000000000:ℚ)⟩,⟨(86497550897/10000000000000:ℚ),(4022311687/5000000000000:ℚ)⟩,⟨(86497550897/10000000000000:ℚ),(86497550897/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0530 : ChartReplay 128 107 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative549d160n128 (by decide) (549/389:ℚ) 3000583192125491119751000243316592909327713873558156193678303634284766429017531348257389865666219316333890883710304733704640108569783066983236564839817723432634017391454954182739520717345286594521830856118761001761771573187338498618703915167430897975640415489492380569097917612750731665052771561458684058977795792981358121881666493413634720439284536585201840371922276368452528720368637043035445865467761332059612047471384153613460739429282986069481136028546765815293727966277346379991195453876290881092376957501456283221417613438352652981216443794150470197821424522435166943748601810442657978351391259440034162887432461109679597631234028504705318767455701888418971877699626439214054264264409574317812068723593738419733850661697095191373597894607974687888667049739526405388321793616113654470326786503353952359793572937708871559005342307702886565975026109660955304293073257617071388586185546317771065238585656001070593247104199328502348639654912241947463283263783156519090426862447871461715481535195486529796405601123540861397403904771789586184712627369566077337807433242056741995348443391907426624293004203325740764278712395416989809685871347989067277430625100027249267967414547678055352281126996135393461405416480433327851987156639731770604444070269203925153231053788116730286888907336452173065117162162971559294436902452349888732267833404003780090581770070328654507309512193926892944741840383657695903186440074400429624295490042765390185791363780581842462653853432988002400314913773107442296838983511467911352452834922205294173852364989903037774624143627435498135679497748745343087734028792091593800958178145844503656870016050742264417910500821101893701807485220277754243574431774154396639340812242370596347897111635315533841542028817994623329528937430372839345938465789197948772215228122047628511185730688998292794667400686708330895149240109323597937465489377837611521893925358138349878156579716845326984240526503989829098521383578650060830205928336510244073713549339475742009386016190555686245282323426720892086115182755977984152787947363491671365276643022374079479937835000943458229210050203744537773770985393264542127137376382374792195240122550745404250987328335278279596301072678658252320714268184907246957179562417447809259570801978579551476006689882423552099964850660600872986751797570498120772404970990159246708928762348186394321134639593718058331882862108197249065732907216736627659973282840541207284925107068162484670492219245406001775484600285958572517849617590120367317301728243393895844337532398196561172995146141847126362509118679139553684425658303732425845761935996254714505399133936793730869955000050358537153362844256926421881108152645915890956150457826351431843606998825161069719893719372528973264717929980479732513086533188830535713176701427355961205 j.val
  caps := ![cap_relativeHlawka330Band2Box0530_0,cap_relativeHlawka330Band2Box0530_1,cap_relativeHlawka330Band2Box0530_2,cap_relativeHlawka330Band2Box0530_3,cap_relativeHlawka330Band2Box0530_4,cap_relativeHlawka330Band2Box0530_5,cap_relativeHlawka330Band2Box0530_6,cap_relativeHlawka330Band2Box0530_7,cap_relativeHlawka330Band2Box0530_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0530_0 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3882473544154546750322289190449976055063030759989043027226665645487960062897301825422658541825028598555505321812163770442764968581049353053542927157757744752230517127981115826199433257084521929208892539807752606117905992787456196331229384840085760 (-25537631427227128279287/5710937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0530_1 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3882809445381603107908030558387947379280586699628650217027785779449761653782813205644758943482245017116447489606551600757042824710495920385928148346302945086779610775730892420047067946997257422393875687880609285535084005568224710017942453441560832 (-51079681808133858392949/11421875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0530_2 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3882875239930265765690117790552484534360103411186322497241572519633860211036546441568557416845815597064707191196140738816328824093971060321113950456690827234108959504867192002888493446370921115482598430454649458769306539302467710159518317581967489 (-102161094064964488377591/22843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0530_3 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3883469656951252676520835263396545903735221015650135548802065426680872612523786972279979831945210160216265096012254219186438523128703705973815979449842178696138719196865439755487872381772510480303214753666720237152361379904420369363998276497473794 (-25544184568566532579287/5710937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0530_4 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3883314990272727515248220748687898491640222416355950324644758320086173013469074989595627777481929853670893963602522644833360737582183473952626180504688604562822676084143951928848549771561868722779017450791923916325249783461042617010176542954782976 (-25543166341594527671007/5710937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0530_5 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3883292225254702939852040871047153929191734082822357632298412342344214749719954486259143144499697527860630266555497995042612098800140013775310017210358415385737326912772504874869764053183954170855372047985170161810345868331825753378589577144467712 (-12771508082552582660637/2855468750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0530_6 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3883163423179036344398854085903888767941456307712009540487424406132796469625189483950524714514106967224721540200811048540260587116652858378456341201242135250265741663146878692931890002425025173624148584638601643076202124092307611348528691410927872 (-51084338609019353759829/11421875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0530_7 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3883272221211404369382197353795650516859867404317419341900257322448669885583142947290757818531492647727981581322387566142023423813961917015431099390419792136270877026047089765737947315099786443891600855969161684486600538558481991333218646514249858 (-51085769127233226624519/11421875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0530_8 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3883318089857561949242030760642995913815498715822389720871494029141805866549682223566399152754526378121940733636871567059381178434968848332566592755267599249574544174514896830204479989311329827497337546328891762734246987498154167649551674021507200 (-51086373217611840496341/11421875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0530_9 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3882983855634113058038636212069337797832303104558410270028435128795426699073687511029423448620583283600802025665151071633595436704101167851755604800805777108369381629940270519022746168037619608378899153193489182072537347596125221292173727024054400 (-102163951881899115504033/22843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0530_10 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3882798714045875294829830276077303723207363638944784104783725490449323406383868742422122289646529283175684659328974574264032667737247298841073498552366738637997668221333607168271778016402566231693520071563595039597225539249157079494899767881068672 (-51079540529845841591079/11421875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0530_11 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3882757585941229374856533968735033060687679623144735399597421752750450414147279656814880757614375809490019426146331258504583161093805575930025530473234243514239348054613474077400610470890100064381714926351123175741426523924285550539389009098240128 (-6538111997966381583/1462000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0530_12 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3883364687817797273009486582821541879019859472839401491213433432738788804650204184946003168799826223163782268678313541062785364410177520631666450676092603596018376916773891947418275373313002101019505448012021702025950686629265832394471844838670599 (-25543493125168136266947/5710937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0530_13 : ReplayLeaf 107 9 := (decodeReplayLeaf 16 3882117326321015811738678089715616467196749210823336834811187418550069738005046623112933442552957055037144330222047980804202243308490307609660039937236996038975843789612937822690767647636515257122499771094882934421453069179015415130641476331012359 (-25535288259516372414423/5710937500000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0530 : ChartTree 107 9 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band2Box0530_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band2Box0530_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band2Box0530_2)
                    (.leaf leaf_relativeHlawka330Band2Box0530_3))))
              (.leaf leaf_relativeHlawka330Band2Box0530_4))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0530_5)
              (.leaf leaf_relativeHlawka330Band2Box0530_6)))
          (.leaf leaf_relativeHlawka330Band2Box0530_7))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0530_8)
            (.leaf leaf_relativeHlawka330Band2Box0530_9))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0530_10)
            (.leaf leaf_relativeHlawka330Band2Box0530_11))))
      (.leaf leaf_relativeHlawka330Band2Box0530_12))
    (.leaf leaf_relativeHlawka330Band2Box0530_13)

private def supportIndex_relativeHlawka330Band2Box0530 {n : ℕ} (start : ℕ) (h : start+n≤107)
    (j : Fin n) : Fin 107 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0530_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0530.support (supportIndex_relativeHlawka330Band2Box0530 0 (by decide) j)).witness).Valid supportGridRelative549d160n128 (549/389:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0530_through107 : ∀ j : Fin 43, ((model_relativeHlawka330Band2Box0530.support (supportIndex_relativeHlawka330Band2Box0530 64 (by decide) j)).witness).Valid supportGridRelative549d160n128 (549/389:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0530 : ∀ j, ((model_relativeHlawka330Band2Box0530.support j).witness).Valid supportGridRelative549d160n128 (549/389:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0530 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0530_through64 a
    rwa [hEq] at hValid
  by_cases ht107 : j.val<107
  · let a : Fin 43 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0530 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0530_through107 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0530_0_valid : leaf_relativeHlawka330Band2Box0530_0.Valid model_relativeHlawka330Band2Box0530 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0530) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0530_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0530_1_valid : leaf_relativeHlawka330Band2Box0530_1.Valid model_relativeHlawka330Band2Box0530 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0530) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0530_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0530_2_valid : leaf_relativeHlawka330Band2Box0530_2.Valid model_relativeHlawka330Band2Box0530 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0530) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0530_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0530_3_valid : leaf_relativeHlawka330Band2Box0530_3.Valid model_relativeHlawka330Band2Box0530 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0530) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0530_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0530_4_valid : leaf_relativeHlawka330Band2Box0530_4.Valid model_relativeHlawka330Band2Box0530 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0530) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0530_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0530_5_valid : leaf_relativeHlawka330Band2Box0530_5.Valid model_relativeHlawka330Band2Box0530 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0530) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0530_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0530_6_valid : leaf_relativeHlawka330Band2Box0530_6.Valid model_relativeHlawka330Band2Box0530 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0530) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0530_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0530_7_valid : leaf_relativeHlawka330Band2Box0530_7.Valid model_relativeHlawka330Band2Box0530 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0530) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0530_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0530_8_valid : leaf_relativeHlawka330Band2Box0530_8.Valid model_relativeHlawka330Band2Box0530 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0530) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0530_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0530_9_valid : leaf_relativeHlawka330Band2Box0530_9.Valid model_relativeHlawka330Band2Box0530 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0530) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0530_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0530_10_valid : leaf_relativeHlawka330Band2Box0530_10.Valid model_relativeHlawka330Band2Box0530 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0530) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0530_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0530_11_valid : leaf_relativeHlawka330Band2Box0530_11.Valid model_relativeHlawka330Band2Box0530 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0530) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0530_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0530_12_valid : leaf_relativeHlawka330Band2Box0530_12.Valid model_relativeHlawka330Band2Box0530 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0530) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0530_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0530_13_valid : leaf_relativeHlawka330Band2Box0530_13.Valid model_relativeHlawka330Band2Box0530 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0530) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band2Box0530_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0530 : tree_relativeHlawka330Band2Box0530.Valid model_relativeHlawka330Band2Box0530 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0530_0_valid,⟨leaf_relativeHlawka330Band2Box0530_1_valid,⟨leaf_relativeHlawka330Band2Box0530_2_valid,leaf_relativeHlawka330Band2Box0530_3_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0530_4_valid⟩,⟨leaf_relativeHlawka330Band2Box0530_5_valid,leaf_relativeHlawka330Band2Box0530_6_valid⟩⟩,leaf_relativeHlawka330Band2Box0530_7_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0530_8_valid,leaf_relativeHlawka330Band2Box0530_9_valid⟩,⟨leaf_relativeHlawka330Band2Box0530_10_valid,leaf_relativeHlawka330Band2Box0530_11_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0530_12_valid⟩,leaf_relativeHlawka330Band2Box0530_13_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0530 (p : ℝ) (hpa : (2193/640 : ℝ)≤p) (hpb : p≤(549/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (9104429/7310000 : ℝ) (1559970909/731000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0530.orders model_relativeHlawka330Band2Box0530.signs := by
    simpa only [model_relativeHlawka330Band2Box0530,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0530.orders model_relativeHlawka330Band2Box0530.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0530.orders model_relativeHlawka330Band2Box0530.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0530.caps j).Valid (2193/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0530_0_valid
    · exact cap_relativeHlawka330Band2Box0530_1_valid
    · exact cap_relativeHlawka330Band2Box0530_2_valid
    · exact cap_relativeHlawka330Band2Box0530_3_valid
    · exact cap_relativeHlawka330Band2Box0530_4_valid
    · exact cap_relativeHlawka330Band2Box0530_5_valid
    · exact cap_relativeHlawka330Band2Box0530_6_valid
    · exact cap_relativeHlawka330Band2Box0530_7_valid
    · exact cap_relativeHlawka330Band2Box0530_8_valid
  have hExtra : model_relativeHlawka330Band2Box0530.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0530.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0530,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0530.signs i (model_relativeHlawka330Band2Box0530.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0530 p (2193/640 : ℝ) (549/160:ℚ) (549/389:ℚ) supportGridRelative549d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative549d160n128,support_relativeHlawka330Band2Box0530,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0530 valid_relativeHlawka330Band2Box0530
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (2193/640 : ℝ)≤p) (hb : p≤(549/160 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (9104429/7310000 : ℝ) (1559970909/731000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0530 p ha hb X h he ht

#print axioms solution
