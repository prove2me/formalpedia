-- Prove2me | solution 1 for Hlawka320.b1r56p6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:31:36.827365+00:00
-- url     : https://prove2.me/submissions/834c292c-da15-4ed7-aa60-e6680ea1417f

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

def gridExponentsRelative261d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226086532819, 10226086532822), (10453715701924, 10453715701927), (10682874419985, 10682874419988),
  (10913549905049, 10913549905052), (11145729669010, 11145729669013), (11379401506678, 11379401506681), (11614553485409, 11614553485412),
  (11851173935252, 11851173935255), (12089251439586, 12089251439589), (12328774826213, 12328774826216), (12569733158887, 12569733158890),
  (12812115729235, 12812115729238), (13055912049072, 13055912049075), (13301111843055, 13301111843058), (13547705041692, 13547705041695),
  (13795681774647, 13795681774650), (14045032364362, 14045032364365), (14295747319948, 14295747319951), (14547817331344, 14547817331347),
  (14801233263731, 14801233263734), (15055986152181, 15055986152184), (15312067196528, 15312067196531), (15569467756455, 15569467756458),
  (15828179346785, 15828179346788), (16088193632954, 16088193632957), (16349502426675, 16349502426678), (16612097681768, 16612097681771),
  (16875971490157, 16875971490160), (17141116078016, 17141116078019), (17407523802075, 17407523802078), (17675187146050, 17675187146053),
  (17944098717224, 17944098717227), (18214251243139, 18214251243142), (18485637568420, 18485637568423), (18758250651715, 18758250651718),
  (19032083562735, 19032083562738), (19307129479415, 19307129479418), (19583381685158, 19583381685161), (19860833566193, 19860833566196),
  (20139478609006, 20139478609009), (20419310397878, 20419310397881), (20700322612491, 20700322612494), (20982509025624, 20982509025627),
  (21265863500919, 21265863500922), (21550379990730, 21550379990733), (21836052534032, 21836052534035), (22122875254403, 22122875254406),
  (22410842358074, 22410842358077), (22699948132032, 22699948132035), (22990186942193, 22990186942196), (23281553231625, 23281553231628),
  (23574041518827, 23574041518830), (23867646396066, 23867646396069), (24162362527759, 24162362527762), (24458184648907, 24458184648910),
  (24755107563571, 24755107563574), (25053126143403, 25053126143406), (25352235326211, 25352235326214), (25652430114568, 25652430114571),
  (25953705574465, 25953705574468), (26256056834002, 26256056834005), (26559479082109, 26559479082112), (26863967567314, 26863967567317),
  (27169517596539, 27169517596542)
]

def supportGridRelative261d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative261d80n64[i.val]!⟩

theorem supportGridValidRelative261d80n64 : supportGridRelative261d80n64.Valid (261/181:ℚ) (261/181:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (13/4 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (475452570611/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (51394582311/312500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2475452570611/2000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2475452570611/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(13/4:ℚ)) ⟨2475452570611, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14021889487007/10000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14021889487007/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(13/4:ℚ)) ⟨14021889487007, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (13/4 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118099/100000:ℚ),(113283/50000:ℚ),(71317/100000:ℚ),(475452570611/2000000000000:ℚ),(51394582311/312500000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560060_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560060_0_valid : cap_relativeHlawka320Band1BoxCap560060_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560060_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560060_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(285523/100000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560060_1_valid : cap_relativeHlawka320Band1BoxCap560060_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560060_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560060_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(9467/390625:ℚ),(285523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560060_2_valid : cap_relativeHlawka320Band1BoxCap560060_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560060_2) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560060_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560060_3_valid : cap_relativeHlawka320Band1BoxCap560060_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560060_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560060_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(35719/12500000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560060_4_valid : cap_relativeHlawka320Band1BoxCap560060_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560060_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560060_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(155415633119/156250000000:ℚ),(2421617/100000000:ℚ),(2421617/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560060_5_valid : cap_relativeHlawka320Band1BoxCap560060_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560060_5) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560060_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560060_6_valid : cap_relativeHlawka320Band1BoxCap560060_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560060_6) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560060_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(135357/10000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560060_7_valid : cap_relativeHlawka320Band1BoxCap560060_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560060_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560060_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560060_8_valid : cap_relativeHlawka320Band1BoxCap560060_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560060_8) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560060 : ChartReplay 64 109 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative261d80n64 (by decide) (261/181:ℚ) 39709802819941650673151085685245706972946798424509670517789394273454095040310033108405237515034358276100378784764470214650942170905047747541072786929989732341831711164151909359538104830606257800458410141138731363847309330780442277854785279015280048095883756234265055022518867921621123160738199657961768117099493502827250166301892923724315902755562289795407827517497236970235909826017128347953404536525803722748435597526079457761028682650815438923123043477701206258773357670898398120526192829403844212569452949032625127260579639617955407515198814371891797473715142736373698028073382434008130776623658399773317025874387207144533216754265059113507649550555913815148318274444299048419013990830339233317130930014376284438221684614329899599676947308141057857234801654624737404433214240045455010896185163338319855077021522846636534568602435163211552305898041161816342980195714713293585763950633846037423893640486375414396106514158114155792091109403894035112094920732954868972776787789898526743225300756958793066335567062607443965747192458214849720231395321728394763564080796977873790404699202128855686159736690846994765016483206839537176821397499300668625230610952694485473404873476132547199085055813466190414663125352372798739734444522836973512753416244178289992673366437728672442035048760201257417901973009673860903817813957126344515042501502172306997034318493755515379315912944246641438605084583068904107516464401226591859262857533778652629510243815851611132985197642893751870912728265185014477331264597478877553932297804742893079150846334992282899767035682523659846043157280410041518499435009394205511869659494202927072337994631138301694196586809225681444931271765440279757373683303576640783916995967941911575871765920631691792910354455342738438004689297554998468871001588390888460556528571386595164740269372397185242809575330914051149198223992430178605967172075913280940123689179379767276362461497663642574639064173600081018757058802696113321941604710138065675097422002452008668332311439378697428307668790666531822229352535667855680616804829567648143497952697751429908726215551945971488925965275817956796880832814729016181467446041170587129144073153716421135767627633685054175583698797314446599512419410184044344664848314348305306972087170326659042677292717118013792961796774904029754063629198388831673775935522365494885187391872980331041971899769201673713878130375886103676876494970522097932304932322378353722674198178258965620347507227838478884790333030668865807719327636176118160643568929902063356170378157725831870233282707820499930579331525715563185604807803264183836348156138285930885002159650827847814843819268510686975347551413015743111184405846415180378156840271475970910151941217530460724643804017706396139198025142848326960453923170397958002555044002883122030822953021405910229286658084933529407930816560968318352 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560060_0,cap_relativeHlawka320Band1BoxCap560060_1,cap_relativeHlawka320Band1BoxCap560060_2,cap_relativeHlawka320Band1BoxCap560060_3,cap_relativeHlawka320Band1BoxCap560060_4,cap_relativeHlawka320Band1BoxCap560060_5,cap_relativeHlawka320Band1BoxCap560060_6,cap_relativeHlawka320Band1BoxCap560060_7,cap_relativeHlawka320Band1BoxCap560060_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560060_0 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3547276782404285496584277840039146625757347414876790695809672034215904044407839877252055837119341614589697364049756648050066883992237480553008568461174822067154165442714414098213824620627693243973896977105119668465387168470122831648040271734866176 (-1021409255400554859/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_1 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3547172803054223303878320268366997769115142251644109704745650967396315735335294819684820411559760668213609476148567624334769821776226410531963580941385329882539654793945523578533016904868393469479504589638688222610090345525082744394334873908904192 (-2042758594490035829/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_2 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3546378553975700434477759691492861354956350717643535173405458618691070464927154892609751819874783666492302500231216005600863146675672298719665498046634416781337980732764147797088921161687810681487440219639252585384630619116208325718116531303956608 (-1021150600061309543/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_3 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3546377642333102407236101711284853455584792757435288877260997947926314513287087039151072847791308094547932167610067240640944800154745067446552754637546942815289684419054921530586271444926092038891316670060573783726952804533251398176746217701351552 (-1021150343425343809/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_4 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3547251282458466054699363128077287555385317210537120830812720544088292843086580047474868686987783901785792546084301775803363594506225738559808701743122863371657449227435347863215609067468247418210820856993615692074016885577363214693079637551186179 (-2042803823836020929/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_5 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3545914527893193289077948261173320219307022303007663673874161087191749598331920095413967113953309294234930163428429901474976515847304938531905841422285469526243204971497835239727584747772482017981372463372209358212040021280538386607804595770196224 (-255254244823092001/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_6 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3545606028037947099700022089775117269715655124500943235480337454495992793255566352339766644100660997082253757392438716591304137175913449838411406331761774016719699074664800734238096146189981819736362909767231367128424271797202830171388730421772544 (-25523203808719161/6250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_7 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3547154205545218430784186504659500528306660543315435937827898526263754246754206241426369740599098916609444273508908693294396415503333062244685456890668882610573760380452998465355773864324891671266538823248756725038545054103373221809073057378140288 (-2042747876350174431/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_8 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3540043054668797515070799271371200586410255444476484387022331537261903010306757338397051959493057010862938721530315649163907295387700190172493615134902263938614774354288166464632846222222037746030593956226141519584129509319478883394502493723459714 (-1019326346805501601/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_9 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3547248287061357533287084869444380547086626109822019645609783517541506519743767213344992250909781216097452056132115499423504184618188434802374880436069415787830270889626306347863644949525009998957081244139982399411166409374220626537387109602525440 (-2042802062537073443/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_10 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3546548093452042789344314554702274409010978394944220669965811088098484043602949031788286568367314224592705627466170903003855377996697794777401550098999253774952569607510076221094003632143582407468465452244909812518517735531747153427088723591385216 (-1021199431956213309/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_11 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3547370342981796955457785764937637633818805992175454136768642898421169206085024679754496772971559704977481652133026535082937516370304150081492497403472141824837538916987566241754203812366192600956640478857953272997926228168326592690838610127323392 (-127679522678718153/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_12 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3546894231123130747126386087305663730652944648698595577307410938095222855745331311152188066302605203130999826376403739747312607208977106570858363310342985978748721502278302987224459043677801989906530547408096928446265299910336502133489184150880514 (-1021299089963980551/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_13 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3545354987713321464182969410551531802460913781478853666168867586951136772665059595278402665999804700169034620960037310817865834781974748653486207831276524538354748683439948952342196026459064094180590541664873334392281055926581008532138677011448067 (-2041711774632195379/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_14 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3546515925491790528932201724839286921561822002534390181003971192175258919732695742986374492139399888869926145100586522429669147258131461019554920548537311497690131589707695191196863918495110274139403773656919733765425733253354575537974526007804163 (-2042380330888180527/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_15 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3547479219154958853920396541304738145097321879398518433872229935451959886757516699900833062923533104767246734534598448431454322674158571031738780494975020947648196622203463316341237397878255702281814434245249044083308174295717100547170335927271683 (-2042935077702393681/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_16 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3546960885220527857309435418070833971837626156912600720112944270839057691853206441984425732488102702986198945438063761404200160341531136002211612562143846957737280920228626329199760431237161246968264665538549345243552659709143310826962265089212672 (-255329566374806019/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_17 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3546467374011700730603776160583790503241635311327523451991380514922191298703610750846677954105051022387111927947773267892786293544757895034715555804286193455220839587263894885206949817025169853344437306587683577365271768189431581012324632111755392 (-2042352377161316919/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560060_18 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3544967148905096985173306296313371604498139757100158437463451655487718637703452033483111052541412138525877196624120680850956377929434828704976870347397901378090103392309707457353336165088803163416851774158104166326125796688515790624388565250666626 (-127593027439125631/31250000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560060 : ChartTree 109 9 :=
  .split 2 false
    (.split 0 true
      (.split 1 false
        (.split 1 true
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560060_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560060_1))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560060_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560060_3)))
          (.leaf leaf_relativeHlawka320Band1BoxCap560060_4))
        (.split 0 false
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560060_5)
            (.leaf leaf_relativeHlawka320Band1BoxCap560060_6))
          (.leaf leaf_relativeHlawka320Band1BoxCap560060_7)))
      (.leaf leaf_relativeHlawka320Band1BoxCap560060_8))
    (.split 0 true
      (.split 1 false
        (.split 1 true
          (.split 2 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560060_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap560060_10))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560060_11)
              (.leaf leaf_relativeHlawka320Band1BoxCap560060_12)))
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560060_13)
            (.leaf leaf_relativeHlawka320Band1BoxCap560060_14)))
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560060_15)
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560060_16)
            (.leaf leaf_relativeHlawka320Band1BoxCap560060_17))))
      (.leaf leaf_relativeHlawka320Band1BoxCap560060_18))

private def supportIndex_relativeHlawka320Band1BoxCap560060 {n : ℕ} (start : ℕ) (h : start+n≤109)
    (j : Fin n) : Fin 109 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560060_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560060.support (supportIndex_relativeHlawka320Band1BoxCap560060 0 (by decide) j)).witness).Valid supportGridRelative261d80n64 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560060_through109 : ∀ j : Fin 45, ((model_relativeHlawka320Band1BoxCap560060.support (supportIndex_relativeHlawka320Band1BoxCap560060 64 (by decide) j)).witness).Valid supportGridRelative261d80n64 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560060 : ∀ j, ((model_relativeHlawka320Band1BoxCap560060.support j).witness).Valid supportGridRelative261d80n64 (261/181:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560060 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560060_through64 a
    rwa [hEq] at hValid
  by_cases ht109 : j.val<109
  · let a : Fin 45 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560060 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560060_through109 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560060_0_valid : leaf_relativeHlawka320Band1BoxCap560060_0.Valid model_relativeHlawka320Band1BoxCap560060 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560060_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_1_valid : leaf_relativeHlawka320Band1BoxCap560060_1.Valid model_relativeHlawka320Band1BoxCap560060 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560060_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_2_valid : leaf_relativeHlawka320Band1BoxCap560060_2.Valid model_relativeHlawka320Band1BoxCap560060 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560060_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_3_valid : leaf_relativeHlawka320Band1BoxCap560060_3.Valid model_relativeHlawka320Band1BoxCap560060 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560060_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_4_valid : leaf_relativeHlawka320Band1BoxCap560060_4.Valid model_relativeHlawka320Band1BoxCap560060 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560060_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_5_valid : leaf_relativeHlawka320Band1BoxCap560060_5.Valid model_relativeHlawka320Band1BoxCap560060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560060_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_6_valid : leaf_relativeHlawka320Band1BoxCap560060_6.Valid model_relativeHlawka320Band1BoxCap560060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560060_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_7_valid : leaf_relativeHlawka320Band1BoxCap560060_7.Valid model_relativeHlawka320Band1BoxCap560060 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560060_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_8_valid : leaf_relativeHlawka320Band1BoxCap560060_8.Valid model_relativeHlawka320Band1BoxCap560060 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560060_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_9_valid : leaf_relativeHlawka320Band1BoxCap560060_9.Valid model_relativeHlawka320Band1BoxCap560060 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560060_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_10_valid : leaf_relativeHlawka320Band1BoxCap560060_10.Valid model_relativeHlawka320Band1BoxCap560060 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560060_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_11_valid : leaf_relativeHlawka320Band1BoxCap560060_11.Valid model_relativeHlawka320Band1BoxCap560060 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560060_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_12_valid : leaf_relativeHlawka320Band1BoxCap560060_12.Valid model_relativeHlawka320Band1BoxCap560060 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560060_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_13_valid : leaf_relativeHlawka320Band1BoxCap560060_13.Valid model_relativeHlawka320Band1BoxCap560060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560060_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_14_valid : leaf_relativeHlawka320Band1BoxCap560060_14.Valid model_relativeHlawka320Band1BoxCap560060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560060_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_15_valid : leaf_relativeHlawka320Band1BoxCap560060_15.Valid model_relativeHlawka320Band1BoxCap560060 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560060_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_16_valid : leaf_relativeHlawka320Band1BoxCap560060_16.Valid model_relativeHlawka320Band1BoxCap560060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560060_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_17_valid : leaf_relativeHlawka320Band1BoxCap560060_17.Valid model_relativeHlawka320Band1BoxCap560060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560060_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560060_18_valid : leaf_relativeHlawka320Band1BoxCap560060_18.Valid model_relativeHlawka320Band1BoxCap560060 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560060) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560060_18 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560060 : tree_relativeHlawka320Band1BoxCap560060.Valid model_relativeHlawka320Band1BoxCap560060 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560060_0_valid,leaf_relativeHlawka320Band1BoxCap560060_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560060_2_valid,leaf_relativeHlawka320Band1BoxCap560060_3_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560060_4_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560060_5_valid,leaf_relativeHlawka320Band1BoxCap560060_6_valid⟩,leaf_relativeHlawka320Band1BoxCap560060_7_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560060_8_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560060_9_valid,leaf_relativeHlawka320Band1BoxCap560060_10_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560060_11_valid,leaf_relativeHlawka320Band1BoxCap560060_12_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560060_13_valid,leaf_relativeHlawka320Band1BoxCap560060_14_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560060_15_valid,⟨leaf_relativeHlawka320Band1BoxCap560060_16_valid,leaf_relativeHlawka320Band1BoxCap560060_17_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560060_18_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560060 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560060.orders model_relativeHlawka320Band1BoxCap560060.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560060,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560060.orders model_relativeHlawka320Band1BoxCap560060.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560060.orders model_relativeHlawka320Band1BoxCap560060.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560060.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560060_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560060_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560060_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560060_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560060_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560060_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560060_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560060_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560060_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560060.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560060.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560060,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560060.signs i (model_relativeHlawka320Band1BoxCap560060.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560060 p (13/4 : ℝ) (261/80:ℚ) (261/181:ℚ) supportGridRelative261d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative261d80n64,support_relativeHlawka320Band1BoxCap560060,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560060 valid_relativeHlawka320Band1BoxCap560060
private def model_relativeHlawka320Band1BoxCap560061 : ChartReplay 64 128 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative261d80n64 (by decide) (261/181:ℚ) 32861628391770902538895667328234008156575289539009867172002626965370063699726155601841065245487929861625358433285225115528430244622929030015811045795394189018528257890590015368970282163266858289963184922604336447816486069101196521327621085884311048037628641665148364851257985050167372557810113047215189261551144516462932750153216696388427955322563622656789231421253967386598160277590719000549488205221902000912136554645762000828984947390134214566759422183067661008034074566843243391375931205219636554173357934273471647812889707593127066201658407268944259661675658583981455341113647180873011273269991134704572620015611511844249878619781810449882212206608323897612260734873993833015472583001672750125364523068721818335245384063995571951406452031392134845119643016946128119822496626463593173825906547558933510195225352649279980076524857907022582857717910034593731491936198939954601864965272308523831183446095619973205960045006461821334977424685455072120642517963896207011559810383843039618369958578161478434140959510614423304462636695127623879947074748093920854595415388481918129999557213553770676602651661868841461299391749059489996932403993353785396972002027129714226912584995920353518459015407815163479064180192503723955476567363908020022486467858480885068299119075668282502012793406423682268849302671306654633282295656805616522623309941091454332381850080641940300419230057320820029864016672488523648573947516836819256470856093993294284244899059522712481598730278647001965087320518781057485059054692799141319467386162478044160331572815933433762012597614763993999399126677119708716979639658658621469158240079879952358076632847366631023942306209029753699052187083361380889430319952350991519102077892856404733557704810753785305571768589158493591607483299229205057845613612313064527404927530992662432250265984365185630408769525883414911259064671785873931871567943549443126412963814120096592748534702502121836126566072338062608430412611471581859767256338655000251770777046781087559863211260865015617156510132770974940948721575871426307797745476836873192947396321093930781173877996750092125867442713100012612108550759058915639390248555765640746803081181157896811228664564459355052297179446113784241236062697530887710404037962887586219074130761954885757402702359125927000540356356111009271946559487984982966470710897285315824269275183482372547007249697455678230663772578455073606935473263444117077742850906562430282958763782051330661387081855462678480183545528145092082784464801024483639286824311557870629936528630367288150652038423608634386898883999403048202919138569833093531772948424276334197134990760963004891512605294247037035323542643108306990282542354819335724865326080321952871544353989597358360877176202426027097403401177523121761292379309119879737599305304505860095919874374691721448147518115760961987685072672598023649825467026549909588756819563561773369174459210714779761937213291223171179216811050349220749853463459292000759122668605861437075748253893931559267694941618338635678600589511264005267638784108045204006681392810453798577072629886863188109450489029636229417624546735350369020240432351712480008827240050428368105835270000722844344463822959634586406592494969033167210308054760672766359538757419540903149412363016394046735867191414912630801639430801424779875112911533397281357954814018017153031601347 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560060_0,cap_relativeHlawka320Band1BoxCap560060_1,cap_relativeHlawka320Band1BoxCap560060_2,cap_relativeHlawka320Band1BoxCap560060_4,cap_relativeHlawka320Band1BoxCap560060_6,cap_relativeHlawka320Band1BoxCap560060_5,cap_relativeHlawka320Band1BoxCap560060_3,cap_relativeHlawka320Band1BoxCap560060_8,cap_relativeHlawka320Band1BoxCap560060_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560061_0 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3546757771249639069998270306271296628835447428260199026362860355465046813753508423266025376843394042559191004253333784934791915351897314404069802598812769591522228544455457164077571956130957866811063838208932651351850854117969238015130913447575808 (-20425196132628441/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_1 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3546614643361714069124983163838814769122737846930097699363148108707366159036641142202986057196726351579109564781493276659947523579507536620178519421499182238359603633030910055531856485111941372475226210547842517937128142312193312967458566451212418 (-2042437168377521739/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_2 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3546315806918009424225486717672613703135878728032620438581264681396542548127086155081275125745495974882945089867201250365720561936055226486507729143057986728615798200156970649847188756734898825374807294326965530565620467023155303805469808811802880 (-2042265106981393539/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_3 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3546238994517374226580296224968933615284776318287638378658352724336498023265503126003836462768728961064951798566732555409662024820139904733540649582305506102217144016307081270477479374467506239893362192417318679788247657328530841069200133805916289 (-5105552053596333/1250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_4 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545982484337159722781504473265048699538585647066401106412834862994812931511779196427489567215777781312424396351600145237423498424051536479783739032391612982019426291617690904457899577968389490595175779159133043528818654532679563291241232854323329 (-255259142470806771/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_5 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545592327352041883772101534547874095606892030600942715921559638749627936241632213905518153597956932468365092423906779740877105211994687831755162007625893138553926623102013170257933722699809034158947113193495666136621845410685930723596974869610625 (-2041848417596762871/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_6 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545867148525015892481887238679641337623518783190518733070750878196117952643104639370930747897864817276076425602751962330489614599475944291158534905441898548398222708774629558982163429780165877611812429210995146503344554794065961697852868508311681 (-204200668577880633/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_7 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545866653633320021235405042168091165296575038513514669368123297915729904268523488672044395274963161904992601951007935348231152260090357767818245609096349461368198760380810090951218795445565844155997641683447238598587539688820008763894358148284545 (-2042006457373375101/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_8 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545469880727632501560686789570076280652333103065507224607104847244130991291877568548652262299716288670182751779601310492364443415535414217107240435755135780897262390704269382814677324111310002004946994863341122328931095407504116553083829532082307 (-2041777940998645779/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_9 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545469437929799000240539183776715763834159255817000298811331255887127019448078160012382207199427681533009042446760046445572147118082102641772256629897354980995515975300206047999749442423891777208500624044195989164594312023242004442544997423317121 (-63805551936152181/15625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_10 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3546618368072901907154271406100335017411056824625813467036020445470828861018289575521352681764287989417585194477042827373628393493878073202080317806904500504213717761774512491385997003341725544150571592224400543972206954462747237343940523613806720 (-63826228104630351/15625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_11 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3546717268271345751745195714525275013046521098116763384179679215625172375166800651615488919852282326721655736988657787350558031868080189575815926495154188309415020663625459252856700562438725759090323784202038402220012062427269489337103170756903173 (-8169985088524509/2000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_12 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3546296037297093167373149834073371419395874797377943051110735124696888157559512736771234252162073283442861964651668856410301113771732904391391471063712415369607294709802330317411768990771901054329678750883201618519074478835974106510011004614836482 (-2042253716622710721/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_13 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3546482220762586498145578892742993025564541486323671307470068378382920061668240266969764001865097580109952363729942435509178502855435690091427597636633945655439413666202563989881663751804090431514256767537443521879199106304872974052899731106136325 (-2042360913273093351/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_14 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545725349030591614548943371118233193410352734033303264994615144401041838081994039238075913007508888492281835386861376722990856251380985499704316136883714248478861345844768928229771637235428209720967708835335715290862594425102602858922655485649027 (-2041925015630847663/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_15 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3546408481899853903611627576415954729009517610947443231520729719652771217800911962046175979536317931763260034729605228803959096339823200766040445769345671644455353959310488284106094995288601356480117763479241622331756845167118905565585484730827013 (-1021159220856310299/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_16 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545924816431088051366946432183770362579984195176962539332166275292005079235597519101417199205795824330604149708775198026793911642599015538936295180371960004130974055289890571327584767226313314432126878501801079692978880340109083009597815954550912 (-8168159695311441/2000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_17 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3545628610727452052951162610857330704295010975678707969158964015081855538264784246250189141205672437659647859099179845537588312116632407340416358564077442473039140060229893629091729216506069257477842108633454859183572017366489563043825348669907072 (-2041869370425099231/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_18 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3546630115238953298660988570190313959929209789697728733482288672575758177739460127607862936786544828957234284731895641596192711918957569715513267724288657104369893222460804884763414719143354534380296621878632909014165586093064157480410395118371077 (-40848921385681389/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_19 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3546353653109302476440200565969514205762912657415306464635892916805829083376035090066785386229183586404846710118381990306007950343792980450545577899688474329784912995814984638431088684801018584866936665546353507859088583657844413693529530923450629 (-510571710363097551/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560061_20 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3544588686992168341928943434979433441388227076034858879614745360151058691024541638669373407327832679884036296573125898263214828959794814297062061209640905226003230038113286028742278084933693912044219801790138494975397563066084410648530821142774023 (-1020635216283081699/250000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560061 : ChartTree 128 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560061_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560061_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560061_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560061_3)))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560061_4)
            (.leaf leaf_relativeHlawka320Band1BoxCap560061_5)))
        (.split 2 false
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560061_6)
            (.leaf leaf_relativeHlawka320Band1BoxCap560061_7))
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560061_8)
            (.leaf leaf_relativeHlawka320Band1BoxCap560061_9))))
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560061_10)
              (.leaf leaf_relativeHlawka320Band1BoxCap560061_11))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560061_12)
              (.leaf leaf_relativeHlawka320Band1BoxCap560061_13)))
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560061_14)
            (.leaf leaf_relativeHlawka320Band1BoxCap560061_15)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560061_16)
            (.leaf leaf_relativeHlawka320Band1BoxCap560061_17))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560061_18)
            (.leaf leaf_relativeHlawka320Band1BoxCap560061_19)))))
    (.leaf leaf_relativeHlawka320Band1BoxCap560061_20)

private def supportIndex_relativeHlawka320Band1BoxCap560061 {n : ℕ} (start : ℕ) (h : start+n≤128)
    (j : Fin n) : Fin 128 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560061_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560061.support (supportIndex_relativeHlawka320Band1BoxCap560061 0 (by decide) j)).witness).Valid supportGridRelative261d80n64 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560061_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560061.support (supportIndex_relativeHlawka320Band1BoxCap560061 64 (by decide) j)).witness).Valid supportGridRelative261d80n64 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560061 : ∀ j, ((model_relativeHlawka320Band1BoxCap560061.support j).witness).Valid supportGridRelative261d80n64 (261/181:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560061 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560061_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560061 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560061_through128 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560061_0_valid : leaf_relativeHlawka320Band1BoxCap560061_0.Valid model_relativeHlawka320Band1BoxCap560061 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560061_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_1_valid : leaf_relativeHlawka320Band1BoxCap560061_1.Valid model_relativeHlawka320Band1BoxCap560061 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560061_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_2_valid : leaf_relativeHlawka320Band1BoxCap560061_2.Valid model_relativeHlawka320Band1BoxCap560061 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560061_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_3_valid : leaf_relativeHlawka320Band1BoxCap560061_3.Valid model_relativeHlawka320Band1BoxCap560061 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560061_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_4_valid : leaf_relativeHlawka320Band1BoxCap560061_4.Valid model_relativeHlawka320Band1BoxCap560061 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560061_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_5_valid : leaf_relativeHlawka320Band1BoxCap560061_5.Valid model_relativeHlawka320Band1BoxCap560061 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560061_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_6_valid : leaf_relativeHlawka320Band1BoxCap560061_6.Valid model_relativeHlawka320Band1BoxCap560061 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560061_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_7_valid : leaf_relativeHlawka320Band1BoxCap560061_7.Valid model_relativeHlawka320Band1BoxCap560061 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560061_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_8_valid : leaf_relativeHlawka320Band1BoxCap560061_8.Valid model_relativeHlawka320Band1BoxCap560061 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560061_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_9_valid : leaf_relativeHlawka320Band1BoxCap560061_9.Valid model_relativeHlawka320Band1BoxCap560061 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560061_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_10_valid : leaf_relativeHlawka320Band1BoxCap560061_10.Valid model_relativeHlawka320Band1BoxCap560061 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560061_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_11_valid : leaf_relativeHlawka320Band1BoxCap560061_11.Valid model_relativeHlawka320Band1BoxCap560061 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560061_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_12_valid : leaf_relativeHlawka320Band1BoxCap560061_12.Valid model_relativeHlawka320Band1BoxCap560061 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560061_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_13_valid : leaf_relativeHlawka320Band1BoxCap560061_13.Valid model_relativeHlawka320Band1BoxCap560061 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560061_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_14_valid : leaf_relativeHlawka320Band1BoxCap560061_14.Valid model_relativeHlawka320Band1BoxCap560061 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560061_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_15_valid : leaf_relativeHlawka320Band1BoxCap560061_15.Valid model_relativeHlawka320Band1BoxCap560061 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560061_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_16_valid : leaf_relativeHlawka320Band1BoxCap560061_16.Valid model_relativeHlawka320Band1BoxCap560061 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560061_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_17_valid : leaf_relativeHlawka320Band1BoxCap560061_17.Valid model_relativeHlawka320Band1BoxCap560061 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560061_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_18_valid : leaf_relativeHlawka320Band1BoxCap560061_18.Valid model_relativeHlawka320Band1BoxCap560061 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560061_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_19_valid : leaf_relativeHlawka320Band1BoxCap560061_19.Valid model_relativeHlawka320Band1BoxCap560061 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560061_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560061_20_valid : leaf_relativeHlawka320Band1BoxCap560061_20.Valid model_relativeHlawka320Band1BoxCap560061 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560061) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560061_20 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560061 : tree_relativeHlawka320Band1BoxCap560061.Valid model_relativeHlawka320Band1BoxCap560061 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560061_0_valid,leaf_relativeHlawka320Band1BoxCap560061_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560061_2_valid,leaf_relativeHlawka320Band1BoxCap560061_3_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560061_4_valid,leaf_relativeHlawka320Band1BoxCap560061_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560061_6_valid,leaf_relativeHlawka320Band1BoxCap560061_7_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560061_8_valid,leaf_relativeHlawka320Band1BoxCap560061_9_valid⟩⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560061_10_valid,leaf_relativeHlawka320Band1BoxCap560061_11_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560061_12_valid,leaf_relativeHlawka320Band1BoxCap560061_13_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560061_14_valid,leaf_relativeHlawka320Band1BoxCap560061_15_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560061_16_valid,leaf_relativeHlawka320Band1BoxCap560061_17_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560061_18_valid,leaf_relativeHlawka320Band1BoxCap560061_19_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560061_20_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560061 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560061.orders model_relativeHlawka320Band1BoxCap560061.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560061,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560061.orders model_relativeHlawka320Band1BoxCap560061.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560061.orders model_relativeHlawka320Band1BoxCap560061.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560061.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560060_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560060_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560060_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560060_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560060_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560060_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560060_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560060_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560060_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560061.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560061.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560061,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560061.signs i (model_relativeHlawka320Band1BoxCap560061.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560061 p (13/4 : ℝ) (261/80:ℚ) (261/181:ℚ) supportGridRelative261d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative261d80n64,support_relativeHlawka320Band1BoxCap560061,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560061 valid_relativeHlawka320Band1BoxCap560061
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(261/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560060 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560061 p ha hb X h he ht

#print axioms solution
