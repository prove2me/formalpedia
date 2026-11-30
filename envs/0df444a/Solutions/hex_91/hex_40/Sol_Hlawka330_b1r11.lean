-- Prove2me | solution 1 for Hlawka330.b1r11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:38:44.727039+00:00
-- url     : https://prove2.me/submissions/483a667e-fa82-432a-bcf5-02ade623461f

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
private def cap_relativeHlawka330Band1Box0110_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(225191/100000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0110_0_valid : cap_relativeHlawka330Band1Box0110_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0110_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0110_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(112521/50000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0110_1_valid : cap_relativeHlawka330Band1Box0110_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0110_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0110_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(225191/100000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0110_2_valid : cap_relativeHlawka330Band1Box0110_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0110_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0110_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(1032007/50000000:ℚ),(112521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0110_3_valid : cap_relativeHlawka330Band1Box0110_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0110_3) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0110_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0110_4_valid : cap_relativeHlawka330Band1Box0110_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0110_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0110_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1032007/50000000:ℚ),(1143849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0110_5_valid : cap_relativeHlawka330Band1Box0110_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0110_5) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0110_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954061506579/10000000000000:ℚ),(32229/1562500:ℚ),(32229/1562500:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0110_6_valid : cap_relativeHlawka330Band1Box0110_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0110_6) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0110_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0110_7_valid : cap_relativeHlawka330Band1Box0110_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0110_7) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0110_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1143849/100000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0110_8_valid : cap_relativeHlawka330Band1Box0110_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0110_8) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0110 : ChartReplay 64 90 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative269d80n64 (by decide) (269/189:ℚ) 55266099907623021081909757953436452994889699648914444412116752507919744932381929477912407083250592346363493430410120504536382787439456854822723628763168391496752229257364869384592549984776727653552509160597544348508930643646191994482739135278510280004036242320285537609173794748370282661707260874128157124308919434575835546080824324876454737963446436190169833700148087262910354238363159676285575377268999568985689683404828060826913307579401404116406214155810968268409264792944248090386950881592033248869053882659183463577276569860123312450478593063680471100008674959488761481806165312199512599293192417057156280310079961655137361730663395557357973555683985671961849723497695164949672695241981081885297461219412553006642902296505556288191304932566381767840108083076037230874197625646822235260372479654337589719020053526628746845204339475387695397529406714570176985386053167180891999123081552605505677160348261727925085856705920639243476380696880039712194765212558478440051608232143315782347517445267494121333180634686524705399644494871425748136203424108720369078379295766922950505805312008677454026688202280862442266340165408009266929425399733004249796548274661688391696099401190223763374386552018106816644230997715883206578330322066791799500215825091897296369251386475802222532012999882047326184641137277164861233446881925139396984489403032771862419510535950537036237468301364065985096054266709798500281698179884052652192203534443022387813467145370021580766236836037224445861688162254576812765262490460144884213172755738361891916541406954046328236378734306647227227110678779173784988079921468780545840013612306446653511443194758184421769586928988077032137634230996232890223571240652273021541124153139527880125023471205575148350346303669927541797912097227159532450616218095668473212019037270106701355808741444823969006608542922366158578379586974113159294221009334751094664225450408058166581717379630868226941397995083954132005841763909618612755787819711161081195531538352034838410946025251994309514772732774751789173733681103549729625320972342390567923932950555989973729234266452735473341558454040357176747603456262577997025452940190911607639834149554124933666253243563850996562626675769672562217002473211874839031832193027424087102994140596501703610189009549449968898337918095383630800435520643885324707125352676298788914076185643 j.val
  caps := ![cap_relativeHlawka330Band1Box0110_0,cap_relativeHlawka330Band1Box0110_1,cap_relativeHlawka330Band1Box0110_2,cap_relativeHlawka330Band1Box0110_3,cap_relativeHlawka330Band1Box0110_4,cap_relativeHlawka330Band1Box0110_5,cap_relativeHlawka330Band1Box0110_6,cap_relativeHlawka330Band1Box0110_7,cap_relativeHlawka330Band1Box0110_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0110_0 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3735549263887766344561624490748590592108873613263754094884003436451440954793245012906350483973879127558086970979204350065883870277682215309959441613536076315820949628382081638162859903489193919037482574284703252590199390199381896337967096313413888 (-1075620780835062927/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0110_1 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3735548899230727178383960357252346562459801291454939049802154815985615666381373670606973447848512164212555721882079077309022099923987910910724128584530098069295612151827194809568333063654362723531059720631528903093082581453446536015851997426331777 (-10756206472241151/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0110_2 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3737306207550035900421578093727150866839023689480630852040884462687699256538414758682969094696948467487022389816504798626943394591341508820922754412024433206298410799308586478994164226216755144941912409296928320782549302821396934089558116259090561 (-538063339640656347/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0110_3 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3736998124445691963059104996457080373542382666148667438181017333691290020631474467209320655117693296656512920391085676421351280111677350351781762804456819648662675630774752402367988499698208819138820908789856310085271814029946358248050196924014721 (-8608303587626733/2000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0110_4 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3737108485293941856282103927798364006059837008165659439415055052820395372497600289831324834662598822299895618280384937504679918905459179766285069084128464667652900294597846379027845865542082949311470334473718912176288263783316666112344358125092993 (-1076069717691976773/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0110_5 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3736883778416940594255930149103347521588946865579177753169923530952265980913188012687505237204366731992499856587685693905371834453025952550659545039441909234755034024268951640116217425509709084017766066884927866424793953703598770547688013902246017 (-1076005023999415431/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0110_6 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3737333608921846096990262235969507578048655936608981008887427667753418906051989166860639298737048780454151572964466790197631858179307157663525392063460793759711615621574081284634223346020485941332583130699119111890268773206276566125549839712874627 (-1076134531943255253/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0110_7 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3735381287227306711970246975524232190149046987868472128961703216846677766646846012126901546176079793555897554117923232944500396594546590445857519785997969548163647277345170356770710216015102280514380022799607564043935418812419317265942746390233219 (-537786195516024747/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0110_8 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3735917619591320000293878436499661253253118257500176865252368035426836439712106141306102295866673571035426920255849046099244402168309028193661754374839859229328240837875330153351029891761906576177871294935254365427525677812667320035992136768291078 (-537863413616979777/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0110_9 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3735837994122096491205176102050494022668660748847146400719119593368652540327926075418519605198747323476571281083380648676515510691849434469087359938502251344902411503173206294696140498596917739167856153397412489559761757733448615445219029094498566 (-1075703900447714469/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0110_10 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3736143837190342251820584161974520080896152760409586338133819773468448478974433419207396242335722495771152151359875460768589190107099978618612611866896603456017662087822481413101237717691722500077371472374580186012127492149333549237701362426839302 (-1075791968581692267/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0110_11 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3737245075402090634083185163669659711827664289447913367117561705707661862034063930559518269365992988311027405698236327111705068358450163120504180238164013106715464088289828069351512297866796176981738371163998795850580768974010284616597915883376771 (-1076109042082728513/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0110_12 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3736246201630658761665503397524930202100386478516410197002791316038764214351795344769675116438797974231064558046860044282261023937737845010266876340733003139507975700650050727055519292130463303068014197327497781209699121437858888057959205353029894 (-537910724306961111/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0110_13 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3736239195006118504927946515727075117399177075764408716088520819945385518866281358080140140963219233728750104216768538474979114583394017911128831265883620831182616782755403409376459722480950742193698390348956145399954253831627287437218890891395334 (-134477427296070501/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0110_14 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3736511020781983714368824590140736202150915697986747262677739809075490484196676915771359514702634341313253602120794377955107260019706438057597964616186024644529458319727606580745672680636695882894135090740186201804677151577178524770547836377366791 (-1075897701309314751/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0110 : ChartTree 90 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band1Box0110_0)
              (.leaf leaf_relativeHlawka330Band1Box0110_1))
            (.leaf leaf_relativeHlawka330Band1Box0110_2))
          (.leaf leaf_relativeHlawka330Band1Box0110_3))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band1Box0110_4)
          (.leaf leaf_relativeHlawka330Band1Box0110_5)))
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band1Box0110_6)
            (.leaf leaf_relativeHlawka330Band1Box0110_7))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0110_8)
              (.leaf leaf_relativeHlawka330Band1Box0110_9))
            (.leaf leaf_relativeHlawka330Band1Box0110_10)))
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0110_11)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0110_12)
            (.leaf leaf_relativeHlawka330Band1Box0110_13)))))
    (.leaf leaf_relativeHlawka330Band1Box0110_14)

private def supportIndex_relativeHlawka330Band1Box0110 {n : ℕ} (start : ℕ) (h : start+n≤90)
    (j : Fin n) : Fin 90 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0110_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0110.support (supportIndex_relativeHlawka330Band1Box0110 0 (by decide) j)).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0110_through90 : ∀ j : Fin 26, ((model_relativeHlawka330Band1Box0110.support (supportIndex_relativeHlawka330Band1Box0110 64 (by decide) j)).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0110 : ∀ j, ((model_relativeHlawka330Band1Box0110.support j).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0110 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0110_through64 a
    rwa [hEq] at hValid
  by_cases ht90 : j.val<90
  · let a : Fin 26 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0110 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0110_through90 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0110_0_valid : leaf_relativeHlawka330Band1Box0110_0.Valid model_relativeHlawka330Band1Box0110 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0110) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0110_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0110_1_valid : leaf_relativeHlawka330Band1Box0110_1.Valid model_relativeHlawka330Band1Box0110 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0110) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0110_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0110_2_valid : leaf_relativeHlawka330Band1Box0110_2.Valid model_relativeHlawka330Band1Box0110 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0110) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0110_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0110_3_valid : leaf_relativeHlawka330Band1Box0110_3.Valid model_relativeHlawka330Band1Box0110 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0110) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0110_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0110_4_valid : leaf_relativeHlawka330Band1Box0110_4.Valid model_relativeHlawka330Band1Box0110 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0110) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0110_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0110_5_valid : leaf_relativeHlawka330Band1Box0110_5.Valid model_relativeHlawka330Band1Box0110 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0110) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0110_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0110_6_valid : leaf_relativeHlawka330Band1Box0110_6.Valid model_relativeHlawka330Band1Box0110 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0110) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band1Box0110_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0110_7_valid : leaf_relativeHlawka330Band1Box0110_7.Valid model_relativeHlawka330Band1Box0110 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0110) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0110_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0110_8_valid : leaf_relativeHlawka330Band1Box0110_8.Valid model_relativeHlawka330Band1Box0110 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0110) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band1Box0110_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0110_9_valid : leaf_relativeHlawka330Band1Box0110_9.Valid model_relativeHlawka330Band1Box0110 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0110) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0110_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0110_10_valid : leaf_relativeHlawka330Band1Box0110_10.Valid model_relativeHlawka330Band1Box0110 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0110) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka330Band1Box0110_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0110_11_valid : leaf_relativeHlawka330Band1Box0110_11.Valid model_relativeHlawka330Band1Box0110 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0110) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0110_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0110_12_valid : leaf_relativeHlawka330Band1Box0110_12.Valid model_relativeHlawka330Band1Box0110 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0110) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0110_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0110_13_valid : leaf_relativeHlawka330Band1Box0110_13.Valid model_relativeHlawka330Band1Box0110 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0110) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0110_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0110_14_valid : leaf_relativeHlawka330Band1Box0110_14.Valid model_relativeHlawka330Band1Box0110 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0110) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band1Box0110_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0110 : tree_relativeHlawka330Band1Box0110.Valid model_relativeHlawka330Band1Box0110 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0110_0_valid,leaf_relativeHlawka330Band1Box0110_1_valid⟩,leaf_relativeHlawka330Band1Box0110_2_valid⟩,leaf_relativeHlawka330Band1Box0110_3_valid⟩,⟨leaf_relativeHlawka330Band1Box0110_4_valid,leaf_relativeHlawka330Band1Box0110_5_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0110_6_valid,leaf_relativeHlawka330Band1Box0110_7_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0110_8_valid,leaf_relativeHlawka330Band1Box0110_9_valid⟩,leaf_relativeHlawka330Band1Box0110_10_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0110_11_valid,⟨leaf_relativeHlawka330Band1Box0110_12_valid,leaf_relativeHlawka330Band1Box0110_13_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0110_14_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0110 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(269/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0110.orders model_relativeHlawka330Band1Box0110.signs := by
    simpa only [model_relativeHlawka330Band1Box0110,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0110.orders model_relativeHlawka330Band1Box0110.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0110.orders model_relativeHlawka330Band1Box0110.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0110.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0110_0_valid
    · exact cap_relativeHlawka330Band1Box0110_1_valid
    · exact cap_relativeHlawka330Band1Box0110_2_valid
    · exact cap_relativeHlawka330Band1Box0110_3_valid
    · exact cap_relativeHlawka330Band1Box0110_4_valid
    · exact cap_relativeHlawka330Band1Box0110_5_valid
    · exact cap_relativeHlawka330Band1Box0110_6_valid
    · exact cap_relativeHlawka330Band1Box0110_7_valid
    · exact cap_relativeHlawka330Band1Box0110_8_valid
  have hExtra : model_relativeHlawka330Band1Box0110.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0110.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0110,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0110.signs i (model_relativeHlawka330Band1Box0110.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0110 p (67/20 : ℝ) (269/80:ℚ) (269/189:ℚ) supportGridRelative269d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative269d80n64,support_relativeHlawka330Band1Box0110,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0110 valid_relativeHlawka330Band1Box0110
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(269/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0110 p ha hb X h he ht

#print axioms solution
