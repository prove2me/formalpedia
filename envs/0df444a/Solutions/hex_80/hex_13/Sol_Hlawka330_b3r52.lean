-- Prove2me | solution 1 for Hlawka330.b3r52
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:33:04.023923+00:00
-- url     : https://prove2.me/submissions/864b1b11-e304-4632-b3d3-81b8557dae7b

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

def gridExponentsRelative279d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219749956070, 10219749956073), (10440863269732, 10440863269735), (10663327549690, 10663327549693),
  (10887130701116, 10887130701119), (11112260914282, 11112260914285), (11338706653794, 11338706653797), (11566456648382, 11566456648385),
  (11795499881202, 11795499881205), (12025825580632, 12025825580635), (12257423211518, 12257423211521), (12490282466848, 12490282466851),
  (12724393259829, 12724393259832), (12959745716335, 12959745716338), (13196330167715, 13196330167718), (13434137143927, 13434137143930),
  (13673157366994, 13673157366997), (13913381744745, 13913381744748), (14154801364845, 14154801364848), (14397407489078, 14397407489081),
  (14641191547887, 14641191547890), (14886145135141, 14886145135144), (15132260003131, 15132260003134), (15379528057771, 15379528057774),
  (15627941353998, 15627941354001), (15877492091364, 15877492091367), (16128172609805, 16128172609808), (16379975385578, 16379975385581),
  (16632893027358, 16632893027361), (16886918272494, 16886918272497), (17142043983407, 17142043983410), (17398263144119, 17398263144122),
  (17655568856927, 17655568856930), (17913954339194, 17913954339197), (18173412920256, 18173412920259), (18433938038454, 18433938038457),
  (18695523238261, 18695523238264), (18958162167523, 18958162167526), (19221848574795, 19221848574798), (19486576306766, 19486576306769),
  (19752339305784, 19752339305787), (20019131607459, 20019131607462), (20286947338350, 20286947338353), (20555780713734, 20555780713737),
  (20825626035446, 20825626035449), (21096477689794, 21096477689797), (21368330145539, 21368330145542), (21641177951948, 21641177951951),
  (21915015736903, 21915015736906), (22189838205075, 22189838205078), (22465640136156, 22465640136159), (22742416383147, 22742416383150),
  (23020161870694, 23020161870697), (23298871593487, 23298871593490), (23578540614697, 23578540614700), (23859164064471, 23859164064474),
  (24140737138459, 24140737138462), (24423255096403, 24423255096406), (24706713260749, 24706713260752), (24991107015318, 24991107015321),
  (25276431804003, 25276431804006), (25562683129506, 25562683129509), (25849856552121, 25849856552124), (26137947688537, 26137947688540),
  (26426952210688, 26426952210691)
]

def supportGridRelative279d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative279d80n64[i.val]!⟩

theorem supportGridValidRelative279d80n64 : supportGridRelative279d80n64.Valid (279/199:ℚ) (279/199:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (139/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (55187924391/250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (377701950863/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (305187924391/250000000000 : ℝ) ^ (139/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(305187924391/250000000000:ℚ)) (y:=(2:ℚ)) (p:=(139/40:ℚ)) ⟨305187924391, 250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3429581194773/2500000000000 : ℝ) ^ (139/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3429581194773/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(139/40:ℚ)) ⟨3429581194773, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (139/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1211800541/959100000:ℚ),(1683034629/799250000:ℚ),(727283/1000000:ℚ),(55187924391/250000000000:ℚ),(377701950863/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0520_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1000000000491/1000000000000:ℚ),(167411/100000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0520_0_valid : cap_relativeHlawka330Band3Box0520_0.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0520_0) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0520_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(167411/100000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0520_1_valid : cap_relativeHlawka330Band3Box0520_1.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0520_1) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0520_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(6693/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0520_2_valid : cap_relativeHlawka330Band3Box0520_2.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0520_2) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0520_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0520_3_valid : cap_relativeHlawka330Band3Box0520_3.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0520_3) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0520_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(6693/4000000:ℚ),(1689237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0520_4_valid : cap_relativeHlawka330Band3Box0520_4.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0520_4) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0520_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(463923/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0520_5_valid : cap_relativeHlawka330Band3Box0520_5.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0520_5) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0520_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(463923/50000000:ℚ),(1689237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0520_6_valid : cap_relativeHlawka330Band3Box0520_6.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0520_6) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0520_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0520_7_valid : cap_relativeHlawka330Band3Box0520_7.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0520_7) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0520_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9961975026767/10000000000000:ℚ),(1688367/100000000:ℚ),(1688367/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0520_8_valid : cap_relativeHlawka330Band3Box0520_8.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0520_8) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0520 : ChartReplay 64 65 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative279d80n64 (by decide) (279/199:ℚ) 324253065440784142549353308897902579031550690260261364671247727424783162179243463809473712536428184092376810351828113913808374648676400492858164167222219492116509828573716066806546044230308368660307198171695466062624114861140475551601389542613662128059466219550460904605618215782368137256937150073260611642433947139374271846272296281943957763696708162121913763876001008115245044794626648005806958769763448429543554598152717926457567420526629913108352984922594169258547598567886253324991040675905374412199170189482482155598327599292923438364907640932627747949339623785011050941108422839247562136537587973916279753295903027117291348177397023005088296521033549837443364698783189500105388594358932905262568037820323147089205094743223794312353861577320462610567386791514787465155332540272171756344178848707171333317742366306815925540372848930909805019537108937820362651006834490845780870202048431959489946759203657250420151892676521909320159290496187551695512495566670948438011159824975407518275226856873904834243779212195109093110425846198352896347132099601236766173500155037186145714983992410432375919434281797837039287002201594708386781806750081247595737712505564107195840214486648538596188047887636057683151074164042932293971156878207743017264612907816698128838979342674999050354673484207071105224020530880720661955531303775621714272560781097860989117868878154045494022126581532224065159410314798715331730037729891307121683181867720637372877947752646614452010077628466649494718013308741250996835749504923945195831697443455716674987635734345132679982490390225737668852665068227962033004508188219254228776749790321426060091927756163901165631348078368946329024094401458840269634424128499 j.val
  caps := ![cap_relativeHlawka330Band3Box0520_0,cap_relativeHlawka330Band3Box0520_1,cap_relativeHlawka330Band3Box0520_2,cap_relativeHlawka330Band3Box0520_3,cap_relativeHlawka330Band3Box0520_4,cap_relativeHlawka330Band3Box0520_5,cap_relativeHlawka330Band3Box0520_6,cap_relativeHlawka330Band3Box0520_7,cap_relativeHlawka330Band3Box0520_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0520_0 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3976128229228963144423666780050102595882196496574060762556056762204406934081685537973178071938910371243011407462812356977113832629108933545454770104269364502563174888712884942724863441454837082044186240391759003643879815312332049812767611710710016 (-366022446695155789502497/79925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0520_1 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3975711269951457256821233818781755182679612113814929659196233214365255615075035429533856518675663212678515916510884150842281436349130954265807209033442241413483868815126708191088377743085692303529801435247673201630131988426387240123047910377037952 (-1829920336267786902472191/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0520_2 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3975310902569238918643127502006050490368144551784078581874518012131868517270933970750836507637951701448134953813455095066031130527898076367090308437598205417463609170987084757556248963812423899524455851781332147675575753274657877363441383402742019 (-9148680437658743061/1998125000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0520_3 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3976964413867004912555520266841958710925860664752697116045707785242866941240832547198821659131574432736677914198374883378503711727695112112404394774292051416175011529687002093303340890147427950926117430999193158659769813020790796285274310785474819 (-457624281486912724210787/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0520_4 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3967351455231684840690854953100604622015192204238873481314697867887406831780352357159490465806474705625705864984832540663589521473090725829871202881044553371873629966148222768385805669733241442642145970919464238837830788555384510667923230890033282 (-456518135588295523689919/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0520_5 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3977191491014762266873863368809199314753188205988214526725523548635644387211088346897203127112407607672504936780570660522509529458801070770045676773667965425744933171842100638757327292334510197514202841534258702958652056929726543787214815079538947 (-457650414093729179760081/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0520_6 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3977114678614127243493172765194574589040724681257355790698720155316332256631692446655898890749607083906345265424260358796783842077251805164420250196341722097311589433506209756604921851383049896522333088792665090995175901677429663464680778953761027 (-3661132547254686765112089/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0520_7 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3976029276936656615804773175953611890289377092536817316550082018671400038766236850083527002820461386809805501903015183382517608169089932612434708972774482736368222553128617033982957162089177286016844648179467791724263829041853316209920122604331267 (-3660133386117435703062059/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0520_8 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3976358796665524582422844315383966771961564367146026083554881722115323616687376001311672905344862769056608398145938742571750468087617825817597917171325018609220039495524783017909483010515952801021187401314869773911519495472300046962989788722471171 (-457554595911602928583669/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0520_9 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3976230359246897466429498315903292488793049734873241437812916483077913775892664034795658697470563830656098058989596399455213980759974262426943415010047585894510220006226484984365288492664126859386123692072396946800881739220209090755515355733008640 (-3660318577408256059087089/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0520_10 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3976095358001563718571616912809022537413889047926871705532069281017755560820461713903780482054834637378822205663827318428850875520574307904475687709415378815907441770589056392667176776228388760478611689534179695817877695843423254445717907524133122 (-73203886162534264383/15985000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0520_11 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3975969629463799477141570352653850831062432012865688828843132503597858049469380326745838062056027263548941050344741690667615229233278922376861926368824804775851801560899519107987272902924487134647673109872452106176577511303332369979419837612859522 (-146403140801996284209/31970000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0520 : ChartTree 65 9 :=
  .split 2 false
    (.split 0 true
      (.split 1 false
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band3Box0520_0)
            (.leaf leaf_relativeHlawka330Band3Box0520_1))
          (.leaf leaf_relativeHlawka330Band3Box0520_2))
        (.leaf leaf_relativeHlawka330Band3Box0520_3))
      (.leaf leaf_relativeHlawka330Band3Box0520_4))
    (.split 0 true
      (.split 1 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0520_5)
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0520_6)
            (.leaf leaf_relativeHlawka330Band3Box0520_7)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0520_8)
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band3Box0520_9)
            (.leaf leaf_relativeHlawka330Band3Box0520_10))))
      (.leaf leaf_relativeHlawka330Band3Box0520_11))

private def supportIndex_relativeHlawka330Band3Box0520 {n : ℕ} (start : ℕ) (h : start+n≤65)
    (j : Fin n) : Fin 65 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0520_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0520.support (supportIndex_relativeHlawka330Band3Box0520 0 (by decide) j)).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0520_through65 : ∀ j : Fin 1, ((model_relativeHlawka330Band3Box0520.support (supportIndex_relativeHlawka330Band3Box0520 64 (by decide) j)).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0520 : ∀ j, ((model_relativeHlawka330Band3Box0520.support j).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0520 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0520_through64 a
    rwa [hEq] at hValid
  by_cases ht65 : j.val<65
  · let a : Fin 1 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0520 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0520_through65 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0520_0_valid : leaf_relativeHlawka330Band3Box0520_0.Valid model_relativeHlawka330Band3Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0520_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0520_1_valid : leaf_relativeHlawka330Band3Box0520_1.Valid model_relativeHlawka330Band3Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0520_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0520_2_valid : leaf_relativeHlawka330Band3Box0520_2.Valid model_relativeHlawka330Band3Box0520 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0520) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0520_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0520_3_valid : leaf_relativeHlawka330Band3Box0520_3.Valid model_relativeHlawka330Band3Box0520 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0520) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0520_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0520_4_valid : leaf_relativeHlawka330Band3Box0520_4.Valid model_relativeHlawka330Band3Box0520 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0520) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0520_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0520_5_valid : leaf_relativeHlawka330Band3Box0520_5.Valid model_relativeHlawka330Band3Box0520 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0520) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0520_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0520_6_valid : leaf_relativeHlawka330Band3Box0520_6.Valid model_relativeHlawka330Band3Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band3Box0520_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0520_7_valid : leaf_relativeHlawka330Band3Box0520_7.Valid model_relativeHlawka330Band3Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band3Box0520_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0520_8_valid : leaf_relativeHlawka330Band3Box0520_8.Valid model_relativeHlawka330Band3Box0520 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0520) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0520_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0520_9_valid : leaf_relativeHlawka330Band3Box0520_9.Valid model_relativeHlawka330Band3Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band3Box0520_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0520_10_valid : leaf_relativeHlawka330Band3Box0520_10.Valid model_relativeHlawka330Band3Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0520_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0520_11_valid : leaf_relativeHlawka330Band3Box0520_11.Valid model_relativeHlawka330Band3Box0520 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0520) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0520_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0520 : tree_relativeHlawka330Band3Box0520.Valid model_relativeHlawka330Band3Box0520 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0520_0_valid,leaf_relativeHlawka330Band3Box0520_1_valid⟩,leaf_relativeHlawka330Band3Box0520_2_valid⟩,leaf_relativeHlawka330Band3Box0520_3_valid⟩,leaf_relativeHlawka330Band3Box0520_4_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0520_5_valid,⟨leaf_relativeHlawka330Band3Box0520_6_valid,leaf_relativeHlawka330Band3Box0520_7_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0520_8_valid,⟨leaf_relativeHlawka330Band3Box0520_9_valid,leaf_relativeHlawka330Band3Box0520_10_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0520_11_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0520 (p : ℝ) (hpa : (139/40 : ℝ)≤p) (hpb : p≤(279/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0520.orders model_relativeHlawka330Band3Box0520.signs := by
    simpa only [model_relativeHlawka330Band3Box0520,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0520.orders model_relativeHlawka330Band3Box0520.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0520.orders model_relativeHlawka330Band3Box0520.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0520.caps j).Valid (139/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0520_0_valid
    · exact cap_relativeHlawka330Band3Box0520_1_valid
    · exact cap_relativeHlawka330Band3Box0520_2_valid
    · exact cap_relativeHlawka330Band3Box0520_3_valid
    · exact cap_relativeHlawka330Band3Box0520_4_valid
    · exact cap_relativeHlawka330Band3Box0520_5_valid
    · exact cap_relativeHlawka330Band3Box0520_6_valid
    · exact cap_relativeHlawka330Band3Box0520_7_valid
    · exact cap_relativeHlawka330Band3Box0520_8_valid
  have hExtra : model_relativeHlawka330Band3Box0520.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0520.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0520,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0520.signs i (model_relativeHlawka330Band3Box0520.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0520 p (139/40 : ℝ) (279/80:ℚ) (279/199:ℚ) supportGridRelative279d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative279d80n64,support_relativeHlawka330Band3Box0520,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0520 valid_relativeHlawka330Band3Box0520
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (139/40 : ℝ)≤p) (hb : p≤(279/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0520 p ha hb X h he ht

#print axioms solution
