-- Prove2me | solution 1 for Hlawka330.b1r8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:29:01.947038+00:00
-- url     : https://prove2.me/submissions/48594e08-3df5-4113-b96c-2401cd87ca65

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

def gridExponentsRelative269d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223120779269, 10223120779272), (10447699309133, 10447699309136), (10673722809586, 10673722809589),
  (10901178802370, 10901178802373), (11130055099492, 11130055099495), (11360339792359, 11360339792362), (11592021241454, 11592021241457),
  (11825088066545, 11825088066548), (12059529137372, 12059529137375), (12295333564800, 12295333564803), (12532490692399, 12532490692402),
  (12770990088421, 12770990088424), (13010821538163, 13010821538166), (13251975036683, 13251975036686), (13494440781851, 13494440781854),
  (13738209167712, 13738209167715), (13983270778156, 13983270778159), (14229616380856, 14229616380859), (14477236921483, 14477236921486),
  (14726123518159, 14726123518162), (14976267456160, 14976267456163), (15227660182832, 15227660182835), (15480293302719, 15480293302722),
  (15734158572905, 15734158572908), (15989247898527, 15989247898530), (16245553328483, 16245553328486), (16503067051304, 16503067051307),
  (16761781391191, 16761781391194), (17021688804207, 17021688804210), (17282781874615, 17282781874618), (17545053311353, 17545053311356),
  (17808495944647, 17808495944650), (18073102722749, 18073102722752), (18338866708791, 18338866708794), (18605781077761, 18605781077764),
  (18873839113583, 18873839113586), (19143034206307, 19143034206310), (19413359849390, 19413359849393), (19684809637086, 19684809637089),
  (19957377261910, 19957377261913), (20231056512206, 20231056512209), (20505841269788, 20505841269791), (20781725507660, 20781725507663),
  (21058703287819, 21058703287822), (21336768759128, 21336768759131), (21615916155255, 21615916155258), (21896139792686, 21896139792689),
  (22177434068797, 22177434068800), (22459793459988, 22459793459991), (22743212519881, 22743212519884), (23027685877567, 23027685877570),
  (23313208235918, 23313208235921), (23599774369937, 23599774369940), (23887379125174, 23887379125177), (24176017416175, 24176017416178),
  (24465684224995, 24465684224998), (24756374599736, 24756374599739), (25048083653144, 25048083653147), (25340806561240, 25340806561243),
  (25634538561990, 25634538561993), (25929274954019, 25929274954022), (26225011095355, 26225011095358), (26521742402215, 26521742402218),
  (26819464347819, 26819464347822)
]

def supportGridRelative269d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative269d80n64[i.val]!⟩

theorem supportGridValidRelative269d80n64 : supportGridRelative269d80n64.Valid (269/189:ℚ) (269/189:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (67/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2298713939301/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1582397958219/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12298713939301/10000000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12298713939301/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(67/20:ℚ)) ⟨12298713939301, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (173513898719/125000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(173513898719/125000000000:ℚ)) (y:=(3:ℚ)) (p:=(67/20:ℚ)) ⟨173513898719, 125000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (67/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(7609/6250:ℚ),(273273/125000:ℚ),(720403/1000000:ℚ),(2298713939301/10000000000000:ℚ),(1582397958219/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0080_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(225191/100000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0080_0_valid : cap_relativeHlawka330Band1Box0080_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0080_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0080_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(112521/50000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0080_1_valid : cap_relativeHlawka330Band1Box0080_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0080_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0080_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(225191/100000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0080_2_valid : cap_relativeHlawka330Band1Box0080_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0080_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0080_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(1032007/50000000:ℚ),(112521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0080_3_valid : cap_relativeHlawka330Band1Box0080_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0080_3) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0080_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0080_4_valid : cap_relativeHlawka330Band1Box0080_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0080_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0080_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1032007/50000000:ℚ),(1143849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0080_5_valid : cap_relativeHlawka330Band1Box0080_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0080_5) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0080_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0080_6_valid : cap_relativeHlawka330Band1Box0080_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0080_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0080_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1143849/100000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0080_7_valid : cap_relativeHlawka330Band1Box0080_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0080_7) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0080_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954061506579/10000000000000:ℚ),(32229/1562500:ℚ),(32229/1562500:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0080_8_valid : cap_relativeHlawka330Band1Box0080_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0080_8) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0080 : ChartReplay 64 108 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative269d80n64 (by decide) (269/189:ℚ) 534531384979856120863763383061311747816957666081681239493325962665268470496912852645242313469274036200739958574877659263594237259795079293287756455157178486863101464599224522287958239654679470881153053379915399186641106448751561695494282952420928616961623581539599053015193075985372021998255115687050061678661170023958757552741747750383638920152813975796494149877126859329675353296308090916004667810575615875882623267022119565917283126999159416118821574891612492516551866143737986371530899350629396076231377819506876614325085514416335240930585450111332859909151592619001257403591319194285180303037154726589037967505003305437241770108105207095328001856924714809069303286647189131033634834920151945381193738621741119906853116269806904025401236546778936937807596185661399911625780291550912419912624838717240424796559732107098698662528587523626959312346795320389816844408319055492874940114386134702781884753460703876566063676469022223045478354892982355805034273919769725392808417284402400592056910203186970947702726037533906772137634182348759718395049607784998946847584743055750976168153999290166834978498374325437706770632437889242511605621087097293229717026337513193290985653203260144508758292937168867570185419632860939262708635384310918075825197861496305903151798376723327684632582088056632860762037494838399278794205949635256306864724266485129040682660209659531594165353066291847968064913919534396336005553307040484400698997769257388586355075600215028309094909840709902550174800037985925354505200272067316107015344629481145941994976570305533202531174545630798621733561533428558666080524819321488714612346088850483475843023166557951897471764782554977640690936491295151363050593302360521645555320808479858878231116173691457760086876566890382930610143487248199952909676990603418249609688975929536875935545280791390952674683303346252933028585904243658539917831830356886410325432465823082608516752691920291502041575341688839234484386117229795170674590404081008971803127086766662835706244690284557695001416513437677227436285319222998135529280357675538873128739737666565657781782117597310036810481841062403379745625232097693293401276074036023599922795815335916890805499073057524964899702035255101829982332040815331243722047672315996018031400112727147527284169925962858426561211768854154462072794802301512338311109721639948203521374337825196639409577927601643468997869812336976085828385280846932821966825913590140160969179371037094992993054565208971375885900691721154584027296026683581100575185246676785322848762270321936826669159466264055965549056473849536772866801906867752938800558476495414758041730891436031607678383936438260441852165559758493494347385910165365342224608072141959267964786601968599435563017273084323454038179482526434258554299146142035441949993068127061371092186593588884256868086635 j.val
  caps := ![cap_relativeHlawka330Band1Box0080_0,cap_relativeHlawka330Band1Box0080_1,cap_relativeHlawka330Band1Box0080_2,cap_relativeHlawka330Band1Box0080_3,cap_relativeHlawka330Band1Box0080_4,cap_relativeHlawka330Band1Box0080_5,cap_relativeHlawka330Band1Box0080_6,cap_relativeHlawka330Band1Box0080_7,cap_relativeHlawka330Band1Box0080_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0080_0 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3735761233815323590574558823949547035833963957025292433740567480349600428346734493089700549269130505394512246183115780155931362267370236526112260222915287638166276916568755369724752076596468650872444482028585446320896938437848274264774189642903681 (-1075681797236969943/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_1 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3735553327209061168060790129133332022568208536213527439360009569245104585767861802667466715654891639172175458103844867819667728652324287369289325175359181136890314958690269470037811178679359977433292765561162621895934076759122366340774748815499393 (-537810967652763297/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_2 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3737229603524851877731698912359084217843740029242057346990047380270410609178474350786160530329569434633000912200188852454833940551650069499142683761349851434215897427593696445506778693897107207931555248051589966461718799424484570593388120683970689 (-67256536823831199/15625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_3 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3736997916070240981707540237565005108264019108861415504571799899677207748676351370164977360752524502186170233098859673925301199226992487745234585642781214406773897288628951001030563550136188422626377677267366009305037063840260869465647763539062913 (-1076037875803586919/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_4 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3737084912821044412234225136857259823787960824278104144281499449603887859095131234121411019490233534959964071740866916764059709681307810535439590403230902087846717135418870766347485497287520947043599121350948157119143971510776443013792945544192129 (-538031464565863617/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_5 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3736888779427765296807743109036396242799615660392500475175619140492482722099982137381877109539602839842873039200132241403434828411048934484451289076215977546380712926981662897751229250431980074179623601897921024048125681249295020122486210554359937 (-538003228420706319/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_6 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3726209980360439588624734992990060970045895397184921658243228473712231384849083846526947672417748789788673237729224795199074854251335852600589464936416048964688611180318648456415322209316987297119919161802113920703590836357467166609374613084950657 (-536465788087520919/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_7 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3736359531829086301768389293387362307993940025622743637458928458306045802623670053644234554199933937450140693799681734426594659266133148178861473960066217230281491146362269834316834589529794001381686560374366410073743570247683382833312418297807107 (-268963515353775693/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_8 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3735119229050708337723951257696224079021350890972511772621115114729300737222066086427218386648350267489939843267215084054439452710508702694236959189070317003403886931774989524016315524283226157482417825630683634558461424708073730669071420694724867 (-1075496953603201647/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_9 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3737251717369592215103262097697510735446439692958366674827825326835249341136694856252999673337227485833223662035503410490711733441572783778601460196237256258516898791968019736351145752160912146139212444436230572347953790995891358651178783217287427 (-538055484394285497/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_10 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3736081220367308486303941893888372441268682466517271327719164036280805678754001545990800293092288872758893819303560107530119195551797128995211786013860367498253950778817221837911788994703974591794652099834778079059065419891731436160014731871907970 (-537886972940398617/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_11 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3734814974845276775441754323364258827349974282382739130054094067264918117035457770485076335200532042867736711881958277047750451478182949087010610841570545468736509756848602191052501954761814871154100936783244949906529577379580139999909417513328770 (-33606541296919713/7812500000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_12 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3737328920474197814894475938736194292672813656728118240414468128927524042779073313823312363892628427836136059355597322902543996911031597121153012766642699913033370912724586041843400695706594614465025455080005283238648190370048253613751483943616776 (-107613319563231063/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_13 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3736998801665907486832804978333465168037857447008751224225251978883405549809972732225120493166727938302698710384585969782553830864370993312419014062029054603150110950137600541257238982597783226174073079797890342636963440815226897137370435808657667 (-538019079654000393/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_14 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3736289387442884456261598397903913438846968811210451607114798689559660161207059104433442750106185627830960280342020948482536764422220101779575477075648780489561628394162428657422291828680373070615368635547846254607085900913016238818814111024414979 (-43033355520904419/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_15 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3736673840150030326811631965548489408960508082727097366671436062527674486003013198315329692480430632753544146745697718880517304304552196817980717063415628013850693830193617826197969884025805231584022973992676186630242748572035899429674763420172552 (-53797229107630431/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_16 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3736430405529367038445079298168003942536375943678817102314056855823891158293213928467470518296382260650823159803037125439154731545171411083477131546054742663634198170770848078783896265125133399088363429267130295256341058845434774112434084882415880 (-537937240506764703/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0080_17 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3737259505402074641737333563225883576502759956404377118389402019532141753398098670365495636853546646783140826359815541483910007995531566788278413144961330324250234197553477000173863080271000920691027379444975757712369743569021616447039126737780997 (-538056611698097181/125000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0080 : ChartTree 108 9 :=
  .split 0 false
    (.split 2 true
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band1Box0080_0)
              (.leaf leaf_relativeHlawka330Band1Box0080_1))
            (.leaf leaf_relativeHlawka330Band1Box0080_2))
          (.leaf leaf_relativeHlawka330Band1Box0080_3))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band1Box0080_4)
          (.leaf leaf_relativeHlawka330Band1Box0080_5)))
      (.leaf leaf_relativeHlawka330Band1Box0080_6))
    (.split 2 true
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0080_7)
              (.leaf leaf_relativeHlawka330Band1Box0080_8))
            (.leaf leaf_relativeHlawka330Band1Box0080_9))
          (.split 2 false
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0080_10)
              (.leaf leaf_relativeHlawka330Band1Box0080_11))
            (.leaf leaf_relativeHlawka330Band1Box0080_12)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0080_13)
            (.leaf leaf_relativeHlawka330Band1Box0080_14))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0080_15)
            (.leaf leaf_relativeHlawka330Band1Box0080_16))))
      (.leaf leaf_relativeHlawka330Band1Box0080_17))

private def supportIndex_relativeHlawka330Band1Box0080 {n : ℕ} (start : ℕ) (h : start+n≤108)
    (j : Fin n) : Fin 108 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0080_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0080.support (supportIndex_relativeHlawka330Band1Box0080 0 (by decide) j)).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0080_through108 : ∀ j : Fin 44, ((model_relativeHlawka330Band1Box0080.support (supportIndex_relativeHlawka330Band1Box0080 64 (by decide) j)).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0080 : ∀ j, ((model_relativeHlawka330Band1Box0080.support j).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0080 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0080_through64 a
    rwa [hEq] at hValid
  by_cases ht108 : j.val<108
  · let a : Fin 44 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0080 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0080_through108 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0080_0_valid : leaf_relativeHlawka330Band1Box0080_0.Valid model_relativeHlawka330Band1Box0080 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0080_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_1_valid : leaf_relativeHlawka330Band1Box0080_1.Valid model_relativeHlawka330Band1Box0080 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0080_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_2_valid : leaf_relativeHlawka330Band1Box0080_2.Valid model_relativeHlawka330Band1Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0080_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_3_valid : leaf_relativeHlawka330Band1Box0080_3.Valid model_relativeHlawka330Band1Box0080 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0080_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_4_valid : leaf_relativeHlawka330Band1Box0080_4.Valid model_relativeHlawka330Band1Box0080 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0080_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_5_valid : leaf_relativeHlawka330Band1Box0080_5.Valid model_relativeHlawka330Band1Box0080 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0080_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_6_valid : leaf_relativeHlawka330Band1Box0080_6.Valid model_relativeHlawka330Band1Box0080 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0080_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_7_valid : leaf_relativeHlawka330Band1Box0080_7.Valid model_relativeHlawka330Band1Box0080 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0080_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_8_valid : leaf_relativeHlawka330Band1Box0080_8.Valid model_relativeHlawka330Band1Box0080 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0080_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_9_valid : leaf_relativeHlawka330Band1Box0080_9.Valid model_relativeHlawka330Band1Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0080_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_10_valid : leaf_relativeHlawka330Band1Box0080_10.Valid model_relativeHlawka330Band1Box0080 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0080_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_11_valid : leaf_relativeHlawka330Band1Box0080_11.Valid model_relativeHlawka330Band1Box0080 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0080_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_12_valid : leaf_relativeHlawka330Band1Box0080_12.Valid model_relativeHlawka330Band1Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0080_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_13_valid : leaf_relativeHlawka330Band1Box0080_13.Valid model_relativeHlawka330Band1Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band1Box0080_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_14_valid : leaf_relativeHlawka330Band1Box0080_14.Valid model_relativeHlawka330Band1Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0080_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_15_valid : leaf_relativeHlawka330Band1Box0080_15.Valid model_relativeHlawka330Band1Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0080_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_16_valid : leaf_relativeHlawka330Band1Box0080_16.Valid model_relativeHlawka330Band1Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0080_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0080_17_valid : leaf_relativeHlawka330Band1Box0080_17.Valid model_relativeHlawka330Band1Box0080 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0080) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0080_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0080 : tree_relativeHlawka330Band1Box0080.Valid model_relativeHlawka330Band1Box0080 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0080_0_valid,leaf_relativeHlawka330Band1Box0080_1_valid⟩,leaf_relativeHlawka330Band1Box0080_2_valid⟩,leaf_relativeHlawka330Band1Box0080_3_valid⟩,⟨leaf_relativeHlawka330Band1Box0080_4_valid,leaf_relativeHlawka330Band1Box0080_5_valid⟩⟩,leaf_relativeHlawka330Band1Box0080_6_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0080_7_valid,leaf_relativeHlawka330Band1Box0080_8_valid⟩,leaf_relativeHlawka330Band1Box0080_9_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0080_10_valid,leaf_relativeHlawka330Band1Box0080_11_valid⟩,leaf_relativeHlawka330Band1Box0080_12_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0080_13_valid,leaf_relativeHlawka330Band1Box0080_14_valid⟩,⟨leaf_relativeHlawka330Band1Box0080_15_valid,leaf_relativeHlawka330Band1Box0080_16_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0080_17_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0080 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(269/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0080.orders model_relativeHlawka330Band1Box0080.signs := by
    simpa only [model_relativeHlawka330Band1Box0080,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0080.orders model_relativeHlawka330Band1Box0080.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0080.orders model_relativeHlawka330Band1Box0080.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0080.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0080_0_valid
    · exact cap_relativeHlawka330Band1Box0080_1_valid
    · exact cap_relativeHlawka330Band1Box0080_2_valid
    · exact cap_relativeHlawka330Band1Box0080_3_valid
    · exact cap_relativeHlawka330Band1Box0080_4_valid
    · exact cap_relativeHlawka330Band1Box0080_5_valid
    · exact cap_relativeHlawka330Band1Box0080_6_valid
    · exact cap_relativeHlawka330Band1Box0080_7_valid
    · exact cap_relativeHlawka330Band1Box0080_8_valid
  have hExtra : model_relativeHlawka330Band1Box0080.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0080.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0080,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0080.signs i (model_relativeHlawka330Band1Box0080.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0080 p (67/20 : ℝ) (269/80:ℚ) (269/189:ℚ) supportGridRelative269d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative269d80n64,support_relativeHlawka330Band1Box0080,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0080 valid_relativeHlawka330Band1Box0080
private def model_relativeHlawka330Band1Box0081 : ChartReplay 64 51 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative269d80n64 (by decide) (269/189:ℚ) 533678138596258118279781114753261952231378778440093074643217916260842942154246796813398938420003998136064397822883430275026921196232052571192580596955439779343414754207439200871488665605747947200892875471158896728266145780162013149860871449253507743669150389580572009366587734390697342476920708065983593093390005908845209309739222340429389187422867417615687819900376034482524324325624928058455907259448970544661786655355070206244326328891578276179343421142083282162056513566717711611793468049220574580100570797522454056339030070528748235785366437464827558315232364164302836430266646194015454161910109428369280943810398416673300150015173694138694561144777385482631311137876893970011510059665558053479139323526560753745239918343455396463676527304214135009024179086529660193469009768004926961462897996861140127373494778875544262196373780254712564075141020915500910620036161626502311954839454874815734285131578386911141365954076877378211970027913529678954963047749241423358050866306020127825552145366445848957556632867489802686192749589780084305886022240557150490800525404280577011075827449868844066434817750943362533670776963791733839045260732128343902182173259117925188616524296699984319687666931973766631116804391596883057851735716334790556042302897634021143933578582676701640109208961227082116890683320666950217130092999 j.val
  caps := ![cap_relativeHlawka330Band1Box0080_4,cap_relativeHlawka330Band1Box0080_2,cap_relativeHlawka330Band1Box0080_7,cap_relativeHlawka330Band1Box0080_6,cap_relativeHlawka330Band1Box0080_3,cap_relativeHlawka330Band1Box0080_8,cap_relativeHlawka330Band1Box0080_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0081_0 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 3737203165889502635581495459872118439987493361655585425868538072838401078393159552728993539850869805858297299148174180621255556456386187947287848615529538913165508525528935238159910604368720883939245494362671304076652464341419078258895254614180096 (-1076096989786925863/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0081_1 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 3726743655937452248453680910359365878943567731579506459123626099588291029796660150850729255961477644492741400164689954263450944408533065006829226474458637456697597412089463314602070332947528073876224666282312496894097654513634719850379873453547650 (-1676695711601981/390625000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0081_2 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 3735609223923799833698065584778844804049352099145033263061643397787877621081551617686934827611501863700123517027172192248447850291595875308056948246728913252932770110787988313051941582757897578269579842173171082685057682217016915871207646600626435 (-33613688029037889/7812500000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0081_3 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 3735957940241094214572603096870668071589792271697557286639383494428072510670819634504175698042310343929879510229205466781017593692622700449245638242331884167779923412778673495845131921948988922215002319590226111435557295562694247922803882964025600 (-1075738440736315681/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0081_4 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 3737035345510631436493109425034346841920498606869432385644914405581276002629806030322626664564274867252860396271462185066422976666339092279981111185760464493009589582579549834244889895128491220549302085324646263134979831643342282110825442323202304 (-1076048650707880199/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0081_5 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 3733680344467500372190611083897881752089517604140716105538127552314614146651746523324851098287207051067438651940286658247829734587763512670234978659634078260826807239754143884472166947759520783855539410489660638154787799765918097607325344422834306 (-67192664446190629/15625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0081_6 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 3736893624157001563754533770061135285340005009047788741529138092442101544229620155233013455943156042885860549470111940744331840827696269310372943299479659805367482558734323494784008521039067667448615091097255726108750823490752898955102876368109825 (-1076007842870912787/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0081_7 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 3732754402103928356158005181637531424341162478350498701982137068819823761239107885001262885433611306029786771055518769739362466440387321509482136651863893581831786471314208846894797329205711136248125183172935603508740533400890994497574415824187520 (-42992640493665081/10000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0081 : ChartTree 51 7 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band1Box0081_0)
        (.leaf leaf_relativeHlawka330Band1Box0081_1))
      (.leaf leaf_relativeHlawka330Band1Box0081_2))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0081_3)
          (.leaf leaf_relativeHlawka330Band1Box0081_4))
        (.leaf leaf_relativeHlawka330Band1Box0081_5))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0081_6)
        (.leaf leaf_relativeHlawka330Band1Box0081_7)))

private theorem support_relativeHlawka330Band1Box0081 : ∀ j, ((model_relativeHlawka330Band1Box0081.support j).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band1Box0081_0_valid : leaf_relativeHlawka330Band1Box0081_0.Valid model_relativeHlawka330Band1Box0081 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0081) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0081_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0081_1_valid : leaf_relativeHlawka330Band1Box0081_1.Valid model_relativeHlawka330Band1Box0081 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0081) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0081_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0081_2_valid : leaf_relativeHlawka330Band1Box0081_2.Valid model_relativeHlawka330Band1Box0081 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0081) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0081_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0081_3_valid : leaf_relativeHlawka330Band1Box0081_3.Valid model_relativeHlawka330Band1Box0081 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0081) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band1Box0081_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0081_4_valid : leaf_relativeHlawka330Band1Box0081_4.Valid model_relativeHlawka330Band1Box0081 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0081) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0081_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0081_5_valid : leaf_relativeHlawka330Band1Box0081_5.Valid model_relativeHlawka330Band1Box0081 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0081) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0081_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0081_6_valid : leaf_relativeHlawka330Band1Box0081_6.Valid model_relativeHlawka330Band1Box0081 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0081) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0081_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0081_7_valid : leaf_relativeHlawka330Band1Box0081_7.Valid model_relativeHlawka330Band1Box0081 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0081) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0081_7 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0081 : tree_relativeHlawka330Band1Box0081.Valid model_relativeHlawka330Band1Box0081 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band1Box0081_0_valid,leaf_relativeHlawka330Band1Box0081_1_valid⟩,leaf_relativeHlawka330Band1Box0081_2_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0081_3_valid,leaf_relativeHlawka330Band1Box0081_4_valid⟩,leaf_relativeHlawka330Band1Box0081_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0081_6_valid,leaf_relativeHlawka330Band1Box0081_7_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0081 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(269/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0081.orders model_relativeHlawka330Band1Box0081.signs := by
    simpa only [model_relativeHlawka330Band1Box0081,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0081.orders model_relativeHlawka330Band1Box0081.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0081.orders model_relativeHlawka330Band1Box0081.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0081.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0080_4_valid
    · exact cap_relativeHlawka330Band1Box0080_2_valid
    · exact cap_relativeHlawka330Band1Box0080_7_valid
    · exact cap_relativeHlawka330Band1Box0080_6_valid
    · exact cap_relativeHlawka330Band1Box0080_3_valid
    · exact cap_relativeHlawka330Band1Box0080_8_valid
    · exact cap_relativeHlawka330Band1Box0080_5_valid
  have hExtra : model_relativeHlawka330Band1Box0081.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0081.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0081,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0081.signs i (model_relativeHlawka330Band1Box0081.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0081 p (67/20 : ℝ) (269/80:ℚ) (269/189:ℚ) supportGridRelative269d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative269d80n64,support_relativeHlawka330Band1Box0081,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0081 valid_relativeHlawka330Band1Box0081
private def model_relativeHlawka330Band1Box0082 : ChartReplay 64 42 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative269d80n64 (by decide) (269/189:ℚ) 5788173148290867004731678857197620223693527187545770914564724396549250815654431550901244581827699686446784893185012823076489297053563531995557491636133441287536568977498233702033857423703288920629414430734618704267485108787267834108802507712722275180558008227155632193756424715727744362795322522815623949180288664957882471309981181641352792199826077314846229202412102940540295336747555152867717279205705832719910151530301360822825638686118847493857073603919334873746987159175142333381051816023385317094469898985446737386993118294562278852446253671540437384817026458977116701865768163437281679765516590083030889320324381885696493716973903237271408356367342967492806898166041366427598558843865504975830926373706454258867213467270375189272145340107056645287139344031310184917125195340006874984770915315359914497943370401428315540144975466074323030852159535385227320105588450576634353439860247525492119318925540353873198804287438558933723310134299132802883168425060754374606302470712953759371639932787264611559731273158926994355456420323944889656482816979026165236231440483971637549439014649 j.val
  caps := ![cap_relativeHlawka330Band1Box0080_2,cap_relativeHlawka330Band1Box0080_6,cap_relativeHlawka330Band1Box0080_3,cap_relativeHlawka330Band1Box0080_0,cap_relativeHlawka330Band1Box0080_1,cap_relativeHlawka330Band1Box0080_8,cap_relativeHlawka330Band1Box0080_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0082_0 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3737271903741410557796786630883521343595687475793708462651389847302742803949373145730505502500638968955353215728444063293426148803924661297745730888907507495722745046479968403714253598929340725556760576886561223431546190349828654646758090651037825 (-1076116788685386837/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0082_1 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3736530321558135130931005667010983865558584003497825629899226463036735752436371039890432596174550578516517960751900847941903572450017692554109384380569288237104424807609017043643616077109748970563148861617199816624920591886595755087872952965267714 (-1075903237284658143/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0082_2 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3729474155753853653706344915743996544157183537816926998629426150876683177716450963695579382923679788138410629500547882493789847432819726273051782430579026835729754870507939772133883281861241936671569033570122802396463034897237553413893307064332419 (-42954858857713371/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0082_3 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3736742864518183101653893083414450366369388665415425226749226237849090673530636772160380187010433085114093486027702687990999899524115573354349156541370668884300452728853768285297372966025641817462619347881554449430971810680923725478211178152030338 (-1075964442568049637/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0082_4 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3734943750874011582949464233592479309172497089694178748110166977375178009947485440597247751177401548624253252586958861814435761853409920226176273836834756975400484027487970689525212547442337713094206144378258782379301279713051434925178722565226758 (-1075446389411605797/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0082_5 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3737188449373274270902887408758447565002743706512193596342707739107550675285787026388625158757173419463025582211151203710493118784442425022440739424903978466759786241974419612422519778102994266426882277246344491657191770352573947580407920254779650 (-269023188779151747/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0082_6 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3736261230710064420028402463583394716251687706076260841673929945193343595006966408006015202340839674387534229667805314933943688402822262788749095130240332288903533965885964426381513556261279918532697632346438091262020918508404517095372468660916354 (-268956440570606691/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0082_7 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3734690783076464083479708125378482601532613054460529646800946260427471650990053453072442791418750456714522194352725702374658066799073652290923245628969829670769265483573105957882894432771449050760963401151584227759581764447432620284962942325620998 (-1075373562722176197/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0082 : ChartTree 42 7 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band1Box0082_0)
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0082_1)
            (.leaf leaf_relativeHlawka330Band1Box0082_2))
          (.leaf leaf_relativeHlawka330Band1Box0082_3))
        (.leaf leaf_relativeHlawka330Band1Box0082_4))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0082_5)
          (.leaf leaf_relativeHlawka330Band1Box0082_6))
        (.leaf leaf_relativeHlawka330Band1Box0082_7)))

private theorem support_relativeHlawka330Band1Box0082 : ∀ j, ((model_relativeHlawka330Band1Box0082.support j).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band1Box0082_0_valid : leaf_relativeHlawka330Band1Box0082_0.Valid model_relativeHlawka330Band1Box0082 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0082) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band1Box0082_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0082_1_valid : leaf_relativeHlawka330Band1Box0082_1.Valid model_relativeHlawka330Band1Box0082 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0082) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band1Box0082_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0082_2_valid : leaf_relativeHlawka330Band1Box0082_2.Valid model_relativeHlawka330Band1Box0082 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0082) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0082_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0082_3_valid : leaf_relativeHlawka330Band1Box0082_3.Valid model_relativeHlawka330Band1Box0082 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0082) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0082_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0082_4_valid : leaf_relativeHlawka330Band1Box0082_4.Valid model_relativeHlawka330Band1Box0082 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0082) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0082_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0082_5_valid : leaf_relativeHlawka330Band1Box0082_5.Valid model_relativeHlawka330Band1Box0082 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0082) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0082_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0082_6_valid : leaf_relativeHlawka330Band1Box0082_6.Valid model_relativeHlawka330Band1Box0082 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0082) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0082_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0082_7_valid : leaf_relativeHlawka330Band1Box0082_7.Valid model_relativeHlawka330Band1Box0082 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0082) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0082_7 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0082 : tree_relativeHlawka330Band1Box0082.Valid model_relativeHlawka330Band1Box0082 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band1Box0082_0_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0082_1_valid,leaf_relativeHlawka330Band1Box0082_2_valid⟩,leaf_relativeHlawka330Band1Box0082_3_valid⟩,leaf_relativeHlawka330Band1Box0082_4_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0082_5_valid,leaf_relativeHlawka330Band1Box0082_6_valid⟩,leaf_relativeHlawka330Band1Box0082_7_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0082 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(269/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0082.orders model_relativeHlawka330Band1Box0082.signs := by
    simpa only [model_relativeHlawka330Band1Box0082,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0082.orders model_relativeHlawka330Band1Box0082.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0082.orders model_relativeHlawka330Band1Box0082.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0082.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0080_2_valid
    · exact cap_relativeHlawka330Band1Box0080_6_valid
    · exact cap_relativeHlawka330Band1Box0080_3_valid
    · exact cap_relativeHlawka330Band1Box0080_0_valid
    · exact cap_relativeHlawka330Band1Box0080_1_valid
    · exact cap_relativeHlawka330Band1Box0080_8_valid
    · exact cap_relativeHlawka330Band1Box0080_5_valid
  have hExtra : model_relativeHlawka330Band1Box0082.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0082.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0082,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0082.signs i (model_relativeHlawka330Band1Box0082.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0082 p (67/20 : ℝ) (269/80:ℚ) (269/189:ℚ) supportGridRelative269d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative269d80n64,support_relativeHlawka330Band1Box0082,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0082 valid_relativeHlawka330Band1Box0082
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(269/80 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0080 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0081 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0082 p ha hb X h he ht

#print axioms solution
