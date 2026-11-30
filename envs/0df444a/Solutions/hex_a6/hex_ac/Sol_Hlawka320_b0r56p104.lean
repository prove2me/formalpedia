-- Prove2me | solution 1 for Hlawka320.b0r56p104
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:59:16.265275+00:00
-- url     : https://prove2.me/submissions/24c44772-a9f0-4162-96f3-96b301679810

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

def gridExponentsRelative259d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113238266201, 10113238266204), (10226869535864, 10226869535867), (10340892134084, 10340892134087),
  (10455304405843, 10455304405846), (10570104715634, 10570104715637), (10685291447079, 10685291447082), (10800863002564, 10800863002567),
  (10916817802889, 10916817802892), (11033154286916, 11033154286919), (11149870911233, 11149870911236), (11266966149828, 11266966149831),
  (11384438493768, 11384438493771), (11502286450884, 11502286450887), (11620508545471, 11620508545474), (11739103317990, 11739103317993),
  (11858069324778, 11858069324781), (11977405137767, 11977405137770), (12097109344208, 12097109344211), (12217180546406, 12217180546409),
  (12337617361452, 12337617361455), (12458418420975, 12458418420978), (12579582370886, 12579582370889), (12701107871139, 12701107871142),
  (12822993595489, 12822993595492), (12945238231265, 12945238231268), (13067840479139, 13067840479142), (13190799052907, 13190799052910),
  (13314112679269, 13314112679272), (13437780097623, 13437780097626), (13561800059854, 13561800059857), (13686171330131, 13686171330134),
  (13810892684715, 13810892684718), (13935962911759, 13935962911762), (14061380811126, 14061380811129), (14187145194198, 14187145194201),
  (14313254883698, 14313254883701), (14439708713515, 14439708713518), (14566505528527, 14566505528530), (14693644184437, 14693644184440),
  (14821123547600, 14821123547603), (14948942494870, 14948942494873), (15077099913431, 15077099913434), (15205594700651, 15205594700654),
  (15334425763925, 15334425763928), (15463592020526, 15463592020529), (15593092397458, 15593092397461), (15722925831319, 15722925831322),
  (15853091268152, 15853091268155), (15983587663316, 15983587663319), (16114413981345, 16114413981348), (16245569195822, 16245569195825),
  (16377052289244, 16377052289247), (16508862252900, 16508862252903), (16640998086745, 16640998086748), (16773458799278, 16773458799281),
  (16906243407423, 16906243407426), (17039350936411, 17039350936414), (17172780419669, 17172780419672), (17306530898702, 17306530898705),
  (17440601422985, 17440601422988), (17574991049857, 17574991049860), (17709698844411, 17709698844414), (17844723879391, 17844723879394),
  (17980065235089, 17980065235092), (18115721999248, 18115721999251), (18251693266958, 18251693266961), (18387978140562, 18387978140565),
  (18524575729561, 18524575729564), (18661485150521, 18661485150524), (18798705526981, 18798705526984), (18936235989360, 18936235989363),
  (19074075674873, 19074075674876), (19212223727445, 19212223727448), (19350679297617, 19350679297620), (19489441542475, 19489441542478),
  (19628509625556, 19628509625559), (19767882716775, 19767882716778), (19907559992341, 19907559992344), (20047540634682, 20047540634685),
  (20187823832365, 20187823832368), (20328408780024, 20328408780027), (20469294678284, 20469294678287), (20610480733686, 20610480733689),
  (20751966158620, 20751966158623), (20893750171252, 20893750171255), (21035831995452, 21035831995455), (21178210860733, 21178210860736),
  (21320886002175, 21320886002178), (21463856660367, 21463856660370), (21607122081336, 21607122081339), (21750681516490, 21750681516493),
  (21894534222547, 21894534222550), (22038679461479, 22038679461482), (22183116500451, 22183116500454), (22327844611759, 22327844611762),
  (22472863072772, 22472863072775), (22618171165874, 22618171165877), (22763768178409, 22763768178412), (22909653402622, 22909653402625),
  (23055826135605, 23055826135608), (23202285679244, 23202285679247), (23349031340161, 23349031340164), (23496062429670, 23496062429673),
  (23643378263714, 23643378263717), (23790978162824, 23790978162827), (23938861452063, 23938861452066), (24087027460976, 24087027460979),
  (24235475523547, 24235475523550), (24384204978144, 24384204978147), (24533215167476, 24533215167479), (24682505438546, 24682505438549),
  (24832075142602, 24832075142605), (24981923635097, 24981923635100), (25132050275639, 25132050275642), (25282454427951, 25282454427954),
  (25433135459827, 25433135459830), (25584092743087, 25584092743090), (25735325653538, 25735325653541), (25886833570931, 25886833570934),
  (26038615878921, 26038615878924), (26190671965025, 26190671965028), (26343001220584, 26343001220587), (26495603040725, 26495603040728),
  (26648476824321, 26648476824324), (26801621973950, 26801621973953), (26955037895865, 26955037895868), (27108723999948, 27108723999951),
  (27262679699683, 27262679699686)
]

def supportGridRelative259d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative259d80n128[i.val]!⟩

theorem supportGridValidRelative259d80n128 : supportGridRelative259d80n128.Valid (259/179:ℚ) (259/179:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (517/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2392590171843/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (414207616257/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12392590171843/10000000000000 : ℝ) ^ (517/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12392590171843/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(517/160:ℚ)) ⟨12392590171843, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14049420636871/10000000000000 : ℝ) ^ (517/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14049420636871/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(517/160:ℚ)) ⟨14049420636871, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (517/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(30345317/25850000:ℚ),(6712233/2937500:ℚ),(709413/1000000:ℚ),(2392590171843/10000000000000:ℚ),(414207616257/2500000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap561040_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001621/5000000000000:ℚ),(298833/100000000:ℚ),(298833/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561040_0_valid : cap_relativeHlawka320Band0BoxCap561040_0.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561040_0) (p:=(517/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(3018773217/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561040_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4986257073449/5000000000000:ℚ),(1248851/50000000:ℚ),(37323/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561040_1_valid : cap_relativeHlawka320Band0BoxCap561040_1.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561040_1) (p:=(517/160:ℚ)) (caps:=![⟨(3018773217/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561040_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001621/5000000000000:ℚ),(349567/25000000:ℚ),(298833/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561040_2_valid : cap_relativeHlawka320Band0BoxCap561040_2.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561040_2) (p:=(517/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561040_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4986257073449/5000000000000:ℚ),(37323/12500000:ℚ),(1248851/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561040_3_valid : cap_relativeHlawka320Band0BoxCap561040_3.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561040_3) (p:=(517/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(56697467059/5000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(56697467059/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561040_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4986257074877/5000000000000:ℚ),(1397109/100000000:ℚ),(1248851/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561040_4_valid : cap_relativeHlawka320Band0BoxCap561040_4.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561040_4) (p:=(517/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(56697467059/5000000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(56697467059/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561040_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001621/5000000000000:ℚ),(298833/100000000:ℚ),(349567/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561040_5_valid : cap_relativeHlawka320Band0BoxCap561040_5.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561040_5) (p:=(517/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(56697467059/5000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(56697467059/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561040_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4986257074877/5000000000000:ℚ),(1248851/50000000:ℚ),(1397109/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561040_6_valid : cap_relativeHlawka320Band0BoxCap561040_6.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561040_6) (p:=(517/160:ℚ)) (caps:=![⟨(3018773217/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(56697467059/5000000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(56697467059/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561040_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4972538437377/5000000000000:ℚ),(1247817/50000000:ℚ),(1247817/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561040_7_valid : cap_relativeHlawka320Band0BoxCap561040_7.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561040_7) (p:=(517/160:ℚ)) (caps:=![⟨(3018773217/2500000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(56697467059/5000000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(56697467059/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561040_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(349567/25000000:ℚ),(349567/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561040_8_valid : cap_relativeHlawka320Band0BoxCap561040_8.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561040_8) (p:=(517/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(56697467059/5000000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(56697467059/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap561040 : ChartReplay 128 91 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative259d80n128 (by decide) (259/179:ℚ) 4121695211473233236729060529475726720193802822429534417588806771067138056330432772772730802705684450747011055799461568360231320153063509811547576531531372942424125689715661597884105275785411646541408741343255948018358362878715544739634329584031374231888305467279905210262057353836858061242730310093217465256193424150745986794858134456811620170598447054498344028177327878532473628122192568034761896710418491539153136818351503705067088521658942771802698795808431529425446632533091785130419905659756613627651698011480484958283475225753437985578317672425685190437932209470392030941816274277081108292697993753544531109326825939997264599374300294978664197423321841311118953353416277861647090605072421221730846351195915457574129690207059663072630793159763244497910889170097440451675888131681593087044880799950430184588960879128169198471134806203034904419176795476304420509739615464613566218032821781037590016006058617765957924981364612917015615131932966286100807388720749434298427723894624350382411096002492318194098288699019662690199052817300981570566309066212963433673974059819063976404460358422297701832982065588173102082089219445493688350920837724253488668485453447277282293280540334726590572591208565271545835098485989220798361014539194364693251185210761634080188555156335323897532075591688900689240861359516665121238181637189990261510752160773988180038072622803748752373547127809722282220286714489687845555848052121798454561438979290367062214574908233907545570996442667206006468198700679673533587545462523515312523385461758885020979415414999216703790010887435215564927201755648057441543162519697700928245454825964575396838748493803011236918339711721245186406312708422964212024927563297950088893613033611572011108179386397996142382373324335583944065300597602524441203504049450694923947785181816209321188107518312266411026449506991137742124546828741631383609570757808831394649711963133850465778110941190306165783563236225098631050393262150596105566386066101305284419258194008145523597484271400231843888445508817717547614770139806492152024249311671947124267212319616882953845817201113567687590953212503869234817178003220675086280316906529497526804138838302569598601816371351916729768247235206999141368754128400309093809686718026583102860983342589520581821340096107009376259929031112321047363109543322147123263917996374197387734542626043732302996185866184968804 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap561040_0,cap_relativeHlawka320Band0BoxCap561040_1,cap_relativeHlawka320Band0BoxCap561040_2,cap_relativeHlawka320Band0BoxCap561040_3,cap_relativeHlawka320Band0BoxCap561040_4,cap_relativeHlawka320Band0BoxCap561040_5,cap_relativeHlawka320Band0BoxCap561040_6,cap_relativeHlawka320Band0BoxCap561040_7,cap_relativeHlawka320Band0BoxCap561040_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap561040_0 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3509309524974369970213716945677669159572181315648505418792609868727450578924205088064266192942011440494135107924795453231571013142622644516369778261346808750079655883738167954554819585871133323178128468321707878918799527543784517221340354789998848 (-32651034102115283499069/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561040_1 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3508067424957725931425124715581554090834363738561701746626224992266053616203056091523080828882546507481401340489167232341202851844093933441235383239608937461196777685673324622165020540746084893821363416928752566528419582462247273431977001133834368 (-65278956865489740627741/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561040_2 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3506959857341652303806283258939634606192584572050102804843151803505715505249872499940762111480677133934790693381503586168790357580187683230868484999470194260930837891106698703525155495477670624136050701709209743467015756921548972772505955030761730 (-32629172771149087456671/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561040_3 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3510280189919118769616281804590189927486303983963841582688555722128674684948155852648154024689242978902814041436704606346395084951099080944664480395643382783810826630011734143279475237459053444496056230494098574803927321937898294400874697510846720 (-13064026108929987478589/3231250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561040_4 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3508410957935676398356468213244594734918302309078427929123632067227787018127523418087227646927732425948332243335589868448576285515136743611445368053976145082592113957233857212970434408654278646421973154783594738610825146257349061361185496356061312 (-3264267391632137055741/807812500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561040_5 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3509560669486720855111978355872141473408432424116623837006372371969757316159937964051090170416496523664627045493652780378267427225973691991148751708330690940584275384362858512952037512529111008675748003246299166992390248506109544579309853135831298 (-32653371204943131463047/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561040_6 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3508326070986313785271412736977816532213005967971675645238989616064576809548243638833298676732915131724719758331298012219741021474539585355065134800151261954922472074581421612486092568493290204338063751221815278394925951354951705351694976554807426 (-8160471061729525024331/2019531250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561040_7 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3509316583692773738052255949199153192816596249915858541118307249637454473252554916704795479299939633309628614073132576641062469548690983643093155064993627324306335211954732487978454873469065671797432534344934289409552306725445985453337795143368962 (-32651100039750949649097/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561040_8 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3510435273348545957727342426868597715833681290593857704386028306889101654153703976133434136699996626504741538546367715294040896849555839943286381304944295229209701382279987870001023048328617458785907223550340336316416479345829046500594664241594624 (-32661508768228978445551/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561040_9 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3508494282069155819511078090170006840771790930005553391594248443725852064337129386279858945520025427992741317501904861640411067347947614976186376084576818434737629971625511944303837970330140732160647268495636061441054022068849722088888157111259264 (-1305738016417676262273/323125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561040_10 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3507823781961612027368355068644812576624237851703903022231531218250845641588096070245706104111782585647153783304259923949200313721796652109430874021306329973513976795409982761057947479488209999832339722075031774158995921292090123890217934997647490 (-261097688008477596693/64625000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561040_11 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3509695149793427728599844519142668739090210140970136737138752472955716202402674010219587373076970630507184835710829509702451747200742052091815293154491102136111354339663570042131396890438292467113519593013738280272477395840254846406999752718385410 (-32654622485331803277933/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561040_12 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3510362211706029119174716985703795356748451372840471572877614789208693535741351091304111925849514334317850491948790818961813715126269061144797532604434993437041421974549010752955854949349920230801759678315407581274037054288238055942085016227119362 (-65321657297955542541467/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561040_13 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3509961193150526900424919730328869812716899007367342228435098811427266944636314471991986246272710773445999895411627974112587075042339709590811772171291487077663586880023331774689094122021889161525210145985328927824681370436254893103382046354145538 (-65314197165382099925477/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561040_14 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3508356311473644394063462637231760496884503265371590447497424456812118540600021495899961464126641584663152339947492646529106800472388564314101169630160913615344582359078995804745035627694693401509083980558389719193513075591432422031490629075960066 (-65284330569576005651899/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561040_15 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3510596243384464396453320841828047670385343583752374428844882361044964627156730283862513091418368463998529067862697988551519214724543607870212782780740866346593034394000805017827512453159948546550756101915104066063324204319797630284041891504423170 (-65326012253118887228181/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561040_16 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3510561027933241266832569706832283947327936769311599762724051704034700465580270793629150273002050201488369553993366886568073011842277797963010492077474492989076181062957592320245566293073453464498339381614252187477651820031360564182843402299039874 (-65325358357854853669227/16156250000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap561040 : ChartTree 91 9 :=
  .split 2 true
    (.split 1 false
      (.split 0 true
        (.split 2 false
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561040_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap561040_1))
            (.leaf leaf_relativeHlawka320Band0BoxCap561040_2))
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561040_3)
              (.leaf leaf_relativeHlawka320Band0BoxCap561040_4))
            (.leaf leaf_relativeHlawka320Band0BoxCap561040_5)))
        (.leaf leaf_relativeHlawka320Band0BoxCap561040_6))
      (.split 0 true
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap561040_7)
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap561040_8)
            (.leaf leaf_relativeHlawka320Band0BoxCap561040_9)))
        (.leaf leaf_relativeHlawka320Band0BoxCap561040_10)))
    (.split 0 true
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0BoxCap561040_11)
            (.leaf leaf_relativeHlawka320Band0BoxCap561040_12))
          (.leaf leaf_relativeHlawka320Band0BoxCap561040_13))
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap561040_14)
          (.leaf leaf_relativeHlawka320Band0BoxCap561040_15)))
      (.leaf leaf_relativeHlawka320Band0BoxCap561040_16))

private def supportIndex_relativeHlawka320Band0BoxCap561040 {n : ℕ} (start : ℕ) (h : start+n≤91)
    (j : Fin n) : Fin 91 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap561040_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap561040.support (supportIndex_relativeHlawka320Band0BoxCap561040 0 (by decide) j)).witness).Valid supportGridRelative259d80n128 (259/179:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561040_through91 : ∀ j : Fin 27, ((model_relativeHlawka320Band0BoxCap561040.support (supportIndex_relativeHlawka320Band0BoxCap561040 64 (by decide) j)).witness).Valid supportGridRelative259d80n128 (259/179:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561040 : ∀ j, ((model_relativeHlawka320Band0BoxCap561040.support j).witness).Valid supportGridRelative259d80n128 (259/179:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561040 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561040_through64 a
    rwa [hEq] at hValid
  by_cases ht91 : j.val<91
  · let a : Fin 27 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561040 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561040_through91 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap561040_0_valid : leaf_relativeHlawka320Band0BoxCap561040_0.Valid model_relativeHlawka320Band0BoxCap561040 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561040_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561040_1_valid : leaf_relativeHlawka320Band0BoxCap561040_1.Valid model_relativeHlawka320Band0BoxCap561040 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561040_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561040_2_valid : leaf_relativeHlawka320Band0BoxCap561040_2.Valid model_relativeHlawka320Band0BoxCap561040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561040_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561040_3_valid : leaf_relativeHlawka320Band0BoxCap561040_3.Valid model_relativeHlawka320Band0BoxCap561040 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561040_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561040_4_valid : leaf_relativeHlawka320Band0BoxCap561040_4.Valid model_relativeHlawka320Band0BoxCap561040 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561040_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561040_5_valid : leaf_relativeHlawka320Band0BoxCap561040_5.Valid model_relativeHlawka320Band0BoxCap561040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561040_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561040_6_valid : leaf_relativeHlawka320Band0BoxCap561040_6.Valid model_relativeHlawka320Band0BoxCap561040 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561040_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561040_7_valid : leaf_relativeHlawka320Band0BoxCap561040_7.Valid model_relativeHlawka320Band0BoxCap561040 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap561040_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561040_8_valid : leaf_relativeHlawka320Band0BoxCap561040_8.Valid model_relativeHlawka320Band0BoxCap561040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561040_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561040_9_valid : leaf_relativeHlawka320Band0BoxCap561040_9.Valid model_relativeHlawka320Band0BoxCap561040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561040_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561040_10_valid : leaf_relativeHlawka320Band0BoxCap561040_10.Valid model_relativeHlawka320Band0BoxCap561040 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561040_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561040_11_valid : leaf_relativeHlawka320Band0BoxCap561040_11.Valid model_relativeHlawka320Band0BoxCap561040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap561040_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561040_12_valid : leaf_relativeHlawka320Band0BoxCap561040_12.Valid model_relativeHlawka320Band0BoxCap561040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561040_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561040_13_valid : leaf_relativeHlawka320Band0BoxCap561040_13.Valid model_relativeHlawka320Band0BoxCap561040 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561040_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561040_14_valid : leaf_relativeHlawka320Band0BoxCap561040_14.Valid model_relativeHlawka320Band0BoxCap561040 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap561040_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561040_15_valid : leaf_relativeHlawka320Band0BoxCap561040_15.Valid model_relativeHlawka320Band0BoxCap561040 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561040_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561040_16_valid : leaf_relativeHlawka320Band0BoxCap561040_16.Valid model_relativeHlawka320Band0BoxCap561040 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561040) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561040_16 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap561040 : tree_relativeHlawka320Band0BoxCap561040.Valid model_relativeHlawka320Band0BoxCap561040 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561040_0_valid,leaf_relativeHlawka320Band0BoxCap561040_1_valid⟩,leaf_relativeHlawka320Band0BoxCap561040_2_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561040_3_valid,leaf_relativeHlawka320Band0BoxCap561040_4_valid⟩,leaf_relativeHlawka320Band0BoxCap561040_5_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap561040_6_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561040_7_valid,⟨leaf_relativeHlawka320Band0BoxCap561040_8_valid,leaf_relativeHlawka320Band0BoxCap561040_9_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap561040_10_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561040_11_valid,leaf_relativeHlawka320Band0BoxCap561040_12_valid⟩,leaf_relativeHlawka320Band0BoxCap561040_13_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap561040_14_valid,leaf_relativeHlawka320Band0BoxCap561040_15_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap561040_16_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap561040 (p : ℝ) (hpa : (517/160 : ℝ)≤p) (hpb : p≤(259/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (30345317/25850000 : ℝ) (6712233/2937500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap561040.orders model_relativeHlawka320Band0BoxCap561040.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap561040,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap561040.orders model_relativeHlawka320Band0BoxCap561040.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap561040.orders model_relativeHlawka320Band0BoxCap561040.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap561040.caps j).Valid (517/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap561040_0_valid
    · exact cap_relativeHlawka320Band0BoxCap561040_1_valid
    · exact cap_relativeHlawka320Band0BoxCap561040_2_valid
    · exact cap_relativeHlawka320Band0BoxCap561040_3_valid
    · exact cap_relativeHlawka320Band0BoxCap561040_4_valid
    · exact cap_relativeHlawka320Band0BoxCap561040_5_valid
    · exact cap_relativeHlawka320Band0BoxCap561040_6_valid
    · exact cap_relativeHlawka320Band0BoxCap561040_7_valid
    · exact cap_relativeHlawka320Band0BoxCap561040_8_valid
  have hExtra : model_relativeHlawka320Band0BoxCap561040.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap561040.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap561040,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap561040.signs i (model_relativeHlawka320Band0BoxCap561040.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap561040 p (517/160 : ℝ) (259/80:ℚ) (259/179:ℚ) supportGridRelative259d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative259d80n128,support_relativeHlawka320Band0BoxCap561040,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap561040 valid_relativeHlawka320Band0BoxCap561040
private def model_relativeHlawka320Band0BoxCap561041 : ChartReplay 128 131 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative259d80n128 (by decide) (259/179:ℚ) 13853102968025478717157233632287559882741000734423871099374518933764528565947306383951058184902556703868316325759808501413352288902376461170696825859896719315601164718034301874780032638888548937880275860486646211864361781199631770288231718706321299726306697497371279259467444380165001833544822654406749948534868281059709902042245110870319179831558450517656659339612674901227010562342670076181884827669231189271874303745725576641376014591788619573350464160354289669758241382262788960597080731983723520784597174490006999941332553691535370413965984833652862271485273146969111049311853613480539783950929129977071816582072152834706710055926075482871278320389899358941343909124458701514053146510689148943373432175276338814417235679849447961476634233964951563508766558440502297668607773082485439189046173183498547534540455121698193459616481582630830702478551622598562438473893304844508985373409437172685774442839569382681353796706462748560038585096011256099795208503577990821450888758048620389309195474424339051689043690447798882328537890452117144426112290606230755822029042902949554767813174540892354999350838010526692508836543200140640265455115764054185492032038490821834572133555096702380663214304444539199308039108836876108349968562477091220849051217796963550452153257725001745974524699630314717530110343808244830406027434361066004179508233643199047173488757504632385858057285587223114665704873385281155550282214798644466983597217448163169382659815507847526259903907092735250257879057080362193348135085149375704541941041138308461791741762081727867555485115130840737904764626382228782832254725951329836884276257416760290286894365143602512255273537052458262233477691322189679032204233014447655684049876678087710780623552913264858854517426245418838596866331383377091768674775670839299514212349324442216977415914649048061487406158239139266327656172485461598987037354573834966439115032200408840570506541513697171467503442935240842090710751131246791478301262946014257785032123716695322875183263752698046033151586810291316834533132427502863651148362527683507859539146952835966687698977141573015296116908156208495561649402802582738924722740613191981132677725690599288311836733307821890273400322605665290769292597099917597045962212929254062141230948403736007053822398080022128523272387139436073716218778341630399152123667618582564463823247498854764655007276828754114015966188604049632499116410399233563238894475589653743570879658887795930433920983033999638963360620753312419874043076650135787021209100951362976138460326047474432674809992934344541425017160389083374310429902838543271690617829902520273185620901529907859185315703425939921694941681061085331223318065445506500715653609781399605320254933723538181586842039220083909587346574483157466227130357422314751044306292986131873787199628586123473007113860841618363351703305353355589636550247960144371083976805302725926261344773004401732159275733763746845726250618794218153487569453619859733414470661385943221355723699176528128799516673964418705346800760690204308744329390305088932852779344780001690384138187692502638949804534484281445616530732613884814850050217310725141765918999644495344412333682823890532912828782099678249687193658305670330962563938667169008316594025196076703271042142221430553493672577029204900947209706001432837355542331677958502870287849503462461762661055815500660307795498414808689721121481245407738083119078732374547063154767700 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap561040_0,cap_relativeHlawka320Band0BoxCap561040_3,cap_relativeHlawka320Band0BoxCap561040_1,cap_relativeHlawka320Band0BoxCap561040_7,cap_relativeHlawka320Band0BoxCap561040_4,cap_relativeHlawka320Band0BoxCap561040_2,cap_relativeHlawka320Band0BoxCap561040_8,cap_relativeHlawka320Band0BoxCap561040_5,cap_relativeHlawka320Band0BoxCap561040_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap561041_0 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3509708173259116419482149886751207233949809093452528198510670213064846082684553373867143331671173050043232607657782713238962769504105943519964376053465013342177071578900863791437435423492497156372136395000598876669812225965038609500916069587190016 (-65309487578831180369171/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_1 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3509480783548183239280754913561926628244145642388460848709007390258565976095613109710977604613559746408619810841447869408556720692054164825736747863397775714749210740302369412799806836999976409791831261260853808001863491687138603875313917807526144 (-65305258612611106208991/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_2 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3509103389559440800563106308317193838568640445928857711629307859032138918073214937041461605269658652081762167617115246224265163426549201913287537018995633163602168791155127395808913532646809633559911972868116230421937457196187909225832739570995328 (-4179086927491798899/1034000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_3 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3509059604667793790159027697347530801942176750987236061638729862076750440192773991439429060992619678139910508239269467363012235175800802229362580169814141212042081447189892613148332030539835437947359031839236545590864768629573297345959579454607488 (-65297419612454384269423/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_4 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3509449162573489793064141280828625674678061293758766394088980958019801309820895341584390449500217194905122796888608167358269533398785109835304484721508915681781165160329886033436156859570358182256538332307374996212400229997263841759752071326433536 (-65304668420892496504351/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_5 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3509228623205508406628638382653153601636091849884394810052706084754042461084723441434781594949645092612381833858776568174173050784532864256301401984149101944255936031036531399916434185290108893941608754605373520619550161421016939917567260587950336 (-16325140997142035171199/4039062500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_6 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3508884360913479456974660700398427127112204634241026215693308794080395456991743429924730392332913792328402616946040199903770228337761684180286627613535832964193530151522817277263776921920345338160661753975307292028165834282858997982934974882275456 (-6529415663315878638357/1615625000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_7 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3508883866021783243949785558759098876750062713177972524926611640288865515197269017089738905729153352522621047735805735539171673307797947088126517516234737629582168926655444216493418483358402148790082158916351772327745022701310163908482310632673408 (-65294149160360898680697/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_8 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3509482658927242069213890997082830476970469200436486172844789446128547990939579844019395567950650544330376886078797948474080065631031313297810856388431091989923310911609834925928453736613334214402755824685700192721790443915793828021652306736677120 (-65305291780142011096491/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_9 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3509059682808587514012224595714822254787203635224603636376589602618520395594043007930901249096867490250300378210530718562334647216771611667652119741585824421951328062246973021682525641637387839107135251039512311344558885261379212464552453459722368 (-65297419675997160054219/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_10 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3509277174685597508648090168386111710351998543115817606351654796047434719014786804656617635155314477391622165296520109967576298353251056204253694336414382090830818237517674142883075599225916582553847139526425567556382680716542741295683849721446656 (-10448234800915980537/2585000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_11 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3508890403801559641816903600683550819640756978539122611724178134124199386868735303844667190863686482654486750956901873607119544737551530012062696893424677682175042589981728549787701712875411204624745205716805402610274623267615236092360952610361472 (-510111484338287377383/126220703125000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_12 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3509608960497496391506047112415887005009091062840982041818055756276333181832456801195695932331952849472189090078382868208997330019506386315543261979268686110355086973506606261524687747725198800430344513207614161453882563030521489239266879448252672 (-65307641120726348107569/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_13 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3509343985064583510047277046925421987439214747353783742034235281578903898747017743246186249035849011648747234526489187762486726261284257959636150987942303654265540638833696458515744726944198000788628656368315602138632147960763614631939802558857474 (-65302710551300958771819/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_14 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3509501595046354644503106416911744773955220616882148222294113304943166503446087901458805230202920007317779538855511179796369125778451172547543349920960821327654928496109044289182147433473646486439618648003586904475108452982108954480386001920033024 (-65305642264379047999251/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_15 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3509332915118747602660007249492635581286141212834487598195014421758548824259850682387074904935915700772321533946143922538121254084385602403782028257571763028848358327501661597550535751623510254938654020789214755066638153724064988368793366029893890 (-65302504375914573911751/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_16 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3508874046328653539401184979474356661069606898373775767752023431670638139349507713850763670265109396402665558191706514352484250107143383385739430322816426467962733031535520535701875544922230622720244935939807644733934028708630017771878387823304834 (-32646982454975829495551/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_17 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3510139849052851669777967156766544234919856844672635443420275699932127914002073011393781285476243039907513423284148623621050202831913584130385291195389997320185039974555941506604638885823302557995159636400276978474121671628686595619857067661820165 (-65317519753763124663819/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_18 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3501066270272516023713995851058385659825240726844104992514618330072550619526274730574996515233110588822428638626416955252366220484942832088209478766597352648618372709714350076224893408616705131771438036983927221556707097077321702405765707220738178 (-32574338764644368983023/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_19 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3508523350444574380662659926068916866778272851789085732557278510301319158146712095890029775646547595309068439327583119424574868454265066945179449923089403312054397631652677302101638857411958955828150494430646216103773081372188833013315224019370245 (-65287439490779114471547/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_20 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3509260921400417290560637895629808478518266747792413187263315520095165509494485797046960258843322266574089316095988711949210738465142410224571376105900837678184121410826836006646684345350024655416269529909408815769068845828763656572430505191637253 (-2040661415101200813897/504882812500000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561041_21 : ReplayLeaf 131 9 := (decodeReplayLeaf 16 3506897058190099115654667956699717409375644024480252249268809290765398380164318636979598545758585099074970129701012548016818582406333725122459725236777329011561245920186346543120335809587029448981088650168097448676854906380058741330362051804795010 (-65257177419848451132681/16156250000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap561041 : ChartTree 131 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap561041_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap561041_1))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap561041_2)
              (.leaf leaf_relativeHlawka320Band0BoxCap561041_3)))
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap561041_4)
              (.leaf leaf_relativeHlawka320Band0BoxCap561041_5))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap561041_6)
              (.leaf leaf_relativeHlawka320Band0BoxCap561041_7))))
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561041_8)
              (.leaf leaf_relativeHlawka320Band0BoxCap561041_9))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561041_10)
              (.leaf leaf_relativeHlawka320Band0BoxCap561041_11)))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561041_12)
              (.leaf leaf_relativeHlawka320Band0BoxCap561041_13))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561041_14)
              (.leaf leaf_relativeHlawka320Band0BoxCap561041_15)))))
      (.leaf leaf_relativeHlawka320Band0BoxCap561041_16))
    (.split 2 false
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band0BoxCap561041_17)
        (.leaf leaf_relativeHlawka320Band0BoxCap561041_18))
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band0BoxCap561041_19)
          (.leaf leaf_relativeHlawka320Band0BoxCap561041_20))
        (.leaf leaf_relativeHlawka320Band0BoxCap561041_21)))

private def supportIndex_relativeHlawka320Band0BoxCap561041 {n : ℕ} (start : ℕ) (h : start+n≤131)
    (j : Fin n) : Fin 131 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap561041_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap561041.support (supportIndex_relativeHlawka320Band0BoxCap561041 0 (by decide) j)).witness).Valid supportGridRelative259d80n128 (259/179:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561041_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap561041.support (supportIndex_relativeHlawka320Band0BoxCap561041 64 (by decide) j)).witness).Valid supportGridRelative259d80n128 (259/179:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561041_through131 : ∀ j : Fin 3, ((model_relativeHlawka320Band0BoxCap561041.support (supportIndex_relativeHlawka320Band0BoxCap561041 128 (by decide) j)).witness).Valid supportGridRelative259d80n128 (259/179:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561041 : ∀ j, ((model_relativeHlawka320Band0BoxCap561041.support j).witness).Valid supportGridRelative259d80n128 (259/179:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561041 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561041_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561041 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561041_through128 a
    rwa [hEq] at hValid
  by_cases ht131 : j.val<131
  · let a : Fin 3 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561041 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561041_through131 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap561041_0_valid : leaf_relativeHlawka320Band0BoxCap561041_0.Valid model_relativeHlawka320Band0BoxCap561041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap561041_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_1_valid : leaf_relativeHlawka320Band0BoxCap561041_1.Valid model_relativeHlawka320Band0BoxCap561041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561041_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_2_valid : leaf_relativeHlawka320Band0BoxCap561041_2.Valid model_relativeHlawka320Band0BoxCap561041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap561041_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_3_valid : leaf_relativeHlawka320Band0BoxCap561041_3.Valid model_relativeHlawka320Band0BoxCap561041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561041_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_4_valid : leaf_relativeHlawka320Band0BoxCap561041_4.Valid model_relativeHlawka320Band0BoxCap561041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap561041_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_5_valid : leaf_relativeHlawka320Band0BoxCap561041_5.Valid model_relativeHlawka320Band0BoxCap561041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561041_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_6_valid : leaf_relativeHlawka320Band0BoxCap561041_6.Valid model_relativeHlawka320Band0BoxCap561041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap561041_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_7_valid : leaf_relativeHlawka320Band0BoxCap561041_7.Valid model_relativeHlawka320Band0BoxCap561041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561041_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_8_valid : leaf_relativeHlawka320Band0BoxCap561041_8.Valid model_relativeHlawka320Band0BoxCap561041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561041_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_9_valid : leaf_relativeHlawka320Band0BoxCap561041_9.Valid model_relativeHlawka320Band0BoxCap561041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561041_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_10_valid : leaf_relativeHlawka320Band0BoxCap561041_10.Valid model_relativeHlawka320Band0BoxCap561041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561041_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_11_valid : leaf_relativeHlawka320Band0BoxCap561041_11.Valid model_relativeHlawka320Band0BoxCap561041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561041_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_12_valid : leaf_relativeHlawka320Band0BoxCap561041_12.Valid model_relativeHlawka320Band0BoxCap561041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561041_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_13_valid : leaf_relativeHlawka320Band0BoxCap561041_13.Valid model_relativeHlawka320Band0BoxCap561041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561041_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_14_valid : leaf_relativeHlawka320Band0BoxCap561041_14.Valid model_relativeHlawka320Band0BoxCap561041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561041_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_15_valid : leaf_relativeHlawka320Band0BoxCap561041_15.Valid model_relativeHlawka320Band0BoxCap561041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561041_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_16_valid : leaf_relativeHlawka320Band0BoxCap561041_16.Valid model_relativeHlawka320Band0BoxCap561041 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561041_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_17_valid : leaf_relativeHlawka320Band0BoxCap561041_17.Valid model_relativeHlawka320Band0BoxCap561041 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap561041_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_18_valid : leaf_relativeHlawka320Band0BoxCap561041_18.Valid model_relativeHlawka320Band0BoxCap561041 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561041_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_19_valid : leaf_relativeHlawka320Band0BoxCap561041_19.Valid model_relativeHlawka320Band0BoxCap561041 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap561041_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_20_valid : leaf_relativeHlawka320Band0BoxCap561041_20.Valid model_relativeHlawka320Band0BoxCap561041 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561041_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561041_21_valid : leaf_relativeHlawka320Band0BoxCap561041_21.Valid model_relativeHlawka320Band0BoxCap561041 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561041) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561041_21 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap561041 : tree_relativeHlawka320Band0BoxCap561041.Valid model_relativeHlawka320Band0BoxCap561041 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561041_0_valid,leaf_relativeHlawka320Band0BoxCap561041_1_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap561041_2_valid,leaf_relativeHlawka320Band0BoxCap561041_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561041_4_valid,leaf_relativeHlawka320Band0BoxCap561041_5_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap561041_6_valid,leaf_relativeHlawka320Band0BoxCap561041_7_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561041_8_valid,leaf_relativeHlawka320Band0BoxCap561041_9_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap561041_10_valid,leaf_relativeHlawka320Band0BoxCap561041_11_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561041_12_valid,leaf_relativeHlawka320Band0BoxCap561041_13_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap561041_14_valid,leaf_relativeHlawka320Band0BoxCap561041_15_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap561041_16_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561041_17_valid,leaf_relativeHlawka320Band0BoxCap561041_18_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561041_19_valid,leaf_relativeHlawka320Band0BoxCap561041_20_valid⟩,leaf_relativeHlawka320Band0BoxCap561041_21_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap561041 (p : ℝ) (hpa : (517/160 : ℝ)≤p) (hpb : p≤(259/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (30345317/25850000 : ℝ) (6712233/2937500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap561041.orders model_relativeHlawka320Band0BoxCap561041.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap561041,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap561041.orders model_relativeHlawka320Band0BoxCap561041.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap561041.orders model_relativeHlawka320Band0BoxCap561041.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap561041.caps j).Valid (517/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap561040_0_valid
    · exact cap_relativeHlawka320Band0BoxCap561040_3_valid
    · exact cap_relativeHlawka320Band0BoxCap561040_1_valid
    · exact cap_relativeHlawka320Band0BoxCap561040_7_valid
    · exact cap_relativeHlawka320Band0BoxCap561040_4_valid
    · exact cap_relativeHlawka320Band0BoxCap561040_2_valid
    · exact cap_relativeHlawka320Band0BoxCap561040_8_valid
    · exact cap_relativeHlawka320Band0BoxCap561040_5_valid
    · exact cap_relativeHlawka320Band0BoxCap561040_6_valid
  have hExtra : model_relativeHlawka320Band0BoxCap561041.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap561041.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap561041,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap561041.signs i (model_relativeHlawka320Band0BoxCap561041.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap561041 p (517/160 : ℝ) (259/80:ℚ) (259/179:ℚ) supportGridRelative259d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative259d80n128,support_relativeHlawka320Band0BoxCap561041,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap561041 valid_relativeHlawka320Band0BoxCap561041
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (517/160 : ℝ)≤p) (hb : p≤(259/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (30345317/25850000 : ℝ) (6712233/2937500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap561040 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap561041 p ha hb X h he ht

#print axioms solution
