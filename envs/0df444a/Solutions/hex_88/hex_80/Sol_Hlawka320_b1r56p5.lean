-- Prove2me | solution 1 for Hlawka320.b1r56p5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:31:35.026952+00:00
-- url     : https://prove2.me/submissions/e091d676-cef9-45d5-850c-56ee45a015e6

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
private def cap_relativeHlawka320Band1BoxCap560050_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560050_0_valid : cap_relativeHlawka320Band1BoxCap560050_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560050_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560050_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(285523/100000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560050_1_valid : cap_relativeHlawka320Band1BoxCap560050_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560050_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560050_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(9467/390625:ℚ),(285523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560050_2_valid : cap_relativeHlawka320Band1BoxCap560050_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560050_2) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560050_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(35719/12500000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560050_3_valid : cap_relativeHlawka320Band1BoxCap560050_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560050_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560050_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560050_4_valid : cap_relativeHlawka320Band1BoxCap560050_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560050_4) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560050_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(155415633119/156250000000:ℚ),(2421617/100000000:ℚ),(2421617/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560050_5_valid : cap_relativeHlawka320Band1BoxCap560050_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560050_5) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560050_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560050_6_valid : cap_relativeHlawka320Band1BoxCap560050_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560050_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560050_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(135357/10000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560050_7_valid : cap_relativeHlawka320Band1BoxCap560050_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560050_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560050 : ChartReplay 64 150 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative261d80n64 (by decide) (261/181:ℚ) 5396202130382723257653682640740478648476013998931983474200133365516495750390220573589782918318091578199125661337573386143423493919250750416214328056250710073145581574283691155407648957474344229559850101847722089668208686702414225888295536284904621731947370919621506107699971550897443154230774593134498261286214733910980805860621782079245475230701927087350362737479819321643911390996470757124134940498388484308524403609497428204437325217688921600881449924028923120688221490115734325086364393442438629381473617852760171083385654879036142438509930699033985718530698594319416156698926607455773387169090567562399568162060962386365148047859756167175839036516738589459152133420849291600814148963218051201485858750386052662793408446979666523522424556381528235920823889724477408011495677783191435809904085193382738586631812716218618048263637557701870200179000752793381008612129598782540278196425732665778278090606662281396475117134319700183487477463481574441454007491291069717096449273184687175465043011213346525418578430397754911072693724350247891547966980212096118925409701514850075929149910461827592332156081152728116047331183706128069980689098838639973918900604782992803307451509016078463708189144882051098533151973720614147277736755374926169885931248144822974540556324398181224144238360390752138664017692478778856502867006277927308030338487497961323587200512571152547831275540284056263239848780921631354989083337163567698766235428244969469467664828913180986920518248774381070959135983336087812951739698224144357662621055282081085288054096666023321644227256037774381206238864832467403682661917043878690555134092173885524798563312712471627652189464556959035762836837940122439218215567286636585385702554137466849883256262138905253397152056804515011876586869021853774439344227649381618701181030995024275510424012365708592155406628152438970554655103556561741622466356882994798886692020662869528126687964430388316358141694982450955975845842714847383467499701965781457492713101187661863676414856816357423138633321597174929793994196378109706227260116322182290876496959517363201300561444040314258161827730803563539174970135575140178456169081695764807417405538665993216416108456243043207428682134144626300968928935316204491323665281276222196943571469582566381911833499062868176938257586446515842647950125591384288026153968274739899974184898137846205766693614210535311159113672230030110323286411030497108392956048809983813688558104477946418413303422198154810577935329845064587649328971547676636375086861165108389902006148201688125142973851660434505782748029090751728961200722489858880593084721429077144917634741096920245580734364422968225009832174906230012261410942129872512908294698256873110420974872061547994362970855567555930802782501171767347996907203491256468803222934645273460334677976287464214341314230259209516561132633897489221083969638386934285504389646331954582643178996614868649584014113537494899359709414714350602973673306452348756599056767922421369152748689557220838672955204213886590501569775521780107578224409128280326654311622150592522030897293782661945408233371445210908578829668323944567392863815886332160190991133392226727538583836483672607478676252852897797900880465147468536998075454263773847871135658005627689063941023771774121423334226297529209060657568611757593493913523017400888582501356559708040185594994711727679815745348711790549613601671574505434832515353510512570439060901116618972006644825965136838457248313514427254492082077908040230988577539203306533301087097590440857937201950428058745142321038254754918920360370654455140500157105795397935289830985943680451453317390180251056500484296529765484532841005376600288004750638259408735908831011901370823202560683273275117881335170709537692900482701021280863505135983729049221394582881411350229133212939871410408828155609480943680526581979765377283049193613090484415476692787521996704496412889534373792856740365861023568 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560050_0,cap_relativeHlawka320Band1BoxCap560050_1,cap_relativeHlawka320Band1BoxCap560050_2,cap_relativeHlawka320Band1BoxCap560050_3,cap_relativeHlawka320Band1BoxCap560050_4,cap_relativeHlawka320Band1BoxCap560050_5,cap_relativeHlawka320Band1BoxCap560050_6,cap_relativeHlawka320Band1BoxCap560050_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560050_0 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3547138421104803030981580315578839939017077093480664926501006113047660500821308490684513669926392382601741975903921913107045818703993435633446633032476947871948495794025457042513221202724138615320027738555884354841761320623415361085325564941271169 (-40854776556861189/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_1 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3546656500780439743920834576222676323259283830620803126260862381142781927130425280072047653802401228425020592518090026770194510029261963742047622736842708187269035987871008981569841709077128569035024519770176987973176702609971626053900396050776194 (-510615326571358317/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_2 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3546347844643604818127359001811065433554152204680342088328077572236589851326911634267256994440519844888421173028683823541488718575993268982881578571450746813044844138232112756845936682355416816050588088949642825997968457699034494394342279271694465 (-255285441172568529/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_3 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3546238968470443213272635376705291902581731546917241397629902712032988798850363129656536582893412165859393520579281501110879691991270137391077938939974912200414211940480589808963538121969238477151747319370333713266028005479911019700043267396919425 (-2042220843098619639/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_4 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3546093209842449373582547519633537693305545147277781734856081345896984430268822682128956428105366657436692972818594536646613597176087180800538713443863099006723817700716114874757581519975832141567766329965947448027809562493766861463173203081162881 (-2042136878916356271/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_5 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3545592327352042533599369334930850688937173480748792483617566029262141854352842840899309176518985678127757506006896886261652733559038159630023546717689821725153739841176424593442563883453720367476441529159094832549334838248265380060243196445540481 (-1020924217411755321/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_6 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3546305544427046352489903857946685440983963763166242151123709203954501833826137267882218052614831373900918978535854429831926952924385974431925336332669311547328295656784338551928148519937256332900454465144108433457648817042806131687183639880564865 (-1021129592330571699/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_7 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3545911402261427720795775791333277144179065085518520498508729701706756143406842011420498268641006112123019108112938172854561975118000031451266552528888740970412208775393485869510658194700523906544327415440244063240200655857555606442922985734860929 (-2042032201440089877/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_8 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3545561696160741081011235464223748215660124226416395189260412780552073487171704826371873134690679675585843105708718150618625184642532953876666579136870895898405007726663369255270846608018928763788907563552124779270101374359135505817663255790203009 (-2041830828014404221/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_9 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3545469724446044063726961742357887532177723327156961276068263856228210766819676957725726774031799790494843615226839027885636051516950060605405197564636383546002366640349854423280631802618103479883898470807489347477502636569888304933006718018740353 (-2041777827057278871/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_10 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3547509042891386947186443203615582072685027331917136022624443404979862796385337159237399868992305542969630972351888979984856612508722662726830021962682987745058524200880447706903419110474980081241881500287898183691083562589798583320632644390322434 (-2042952255641576421/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_11 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3545662758254489156254899408652110921042916918040641598487142645562748123510303885073350559404701309961140044689396729678539108665275303782928339295636632340292911969656822324119746616771343320327509462215424918837237183555092822537662096535159042 (-2041889018880891879/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_12 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3546539654246275615685735198960032125571213913802359410581291899993342468073560854038141653699529789470213587638859826282965504810048081142187785445660028385767743998535276989860887731665015734597512212742971635208018128388028887262494033522688258 (-1021197025082972313/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_13 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3544623511739421340908882283872040967958793869097259908088135659714469103634312027752736328137479636487000083987008416179082131100475132024716977545913071608203798346650542243373132608884212776120112862489357981155801953521638595317470346797613314 (-2041290510943606479/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_14 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3546892772494973114889243186255719921451950566733373652074548363832850423873241814961984175339806729200009740166536804062605986077648517716975798393234426504944070874472919287307128106659631076642950220958592789407809218835351987564961656941047938 (-40851946699620417/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_15 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3545042216161329221218248975348600816778385117381596073002170765487501026618846147367544262901360326373649705654726863499088732639242374602674019373545140884795175749571903996479065482704260563301074683779976027161806541634597318451975901101961346 (-102076581166776711/25000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_16 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3546511523560387363964235008191849790481961656412213107506351455539626628360257953688118298618258344962050348562812290325400545912295005555545433642923774012662908161458011300973868763930445700123606364618693314258340722861224564077866534075334917 (-1021188888674260791/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_17 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3544580664537303278489540418107299252937414798337257317112730640142114093824491070552978407228367322001279277861752867998498051279047224524814539564915526474558732305275357217095130716223622816992789698202169593869858552856516890906543509691662597 (-40825317260204571/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_18 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3545662836395283204062078089677858133549917643706220493931312706565379333723424697102619273671610057244099787947199801753484191483672992491791269364495800481408973538286818510927510567598111371416519691576021971384282860840539771333473310857199874 (-2041889019876633003/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_19 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3545662836395283193840866006948159228845124394182362403699364860922948045912279410194016523936427842226747853797785483615082911875008615993211568607833816169682263034014767164354737507054483494171554177424588326454200139872100619673817162048569602 (-2041889030606682069/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_20 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3546732688054721579449487985087737245636510530611538097059868809681793345397261654722896314206530031339616123519181744233921829456312662205642898144398969994043319314205989435449033122493268507370046142105945063881994046619600184872868892465398018 (-20425051505567817/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_21 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3547092812927960043367790612298071495348520790230086917794878353144320148012917681031874149964535504364044865234294541686878927737545256052402384677154563723501712643154806082125807636121379426543678509045583310455895077524722533068424344359633026 (-127669532369606319/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_22 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3546652229083693755633157955330279408286908747608235737004187119416041341844989694350467984759258258441455916542726164123078544477191175432804171442152317039560748557761142849445887198441663962896650231119222494323204846280116513960519534821736709 (-2042458790098774269/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560050_23 : ReplayLeaf 150 8 := (decodeReplayLeaf 16 3546769283993308116713553584314666467925328783060589611699604617539219315198213299151269424544248910983098489027407786009351706064871555046164171734616732049290838611439210919419070896907381887064207913234946023004496516106210736590394873765658886 (-2042526261217928679/500000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560050 : ChartTree 150 8 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560050_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560050_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560050_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560050_3)))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560050_4)
            (.leaf leaf_relativeHlawka320Band1BoxCap560050_5)))
        (.split 2 false
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560050_6)
            (.leaf leaf_relativeHlawka320Band1BoxCap560050_7))
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560050_8)
            (.leaf leaf_relativeHlawka320Band1BoxCap560050_9))))
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560050_10)
              (.leaf leaf_relativeHlawka320Band1BoxCap560050_11))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560050_12)
              (.leaf leaf_relativeHlawka320Band1BoxCap560050_13)))
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560050_14)
              (.leaf leaf_relativeHlawka320Band1BoxCap560050_15))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560050_16)
              (.leaf leaf_relativeHlawka320Band1BoxCap560050_17))))
        (.split 0 true
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560050_18)
              (.leaf leaf_relativeHlawka320Band1BoxCap560050_19))
            (.leaf leaf_relativeHlawka320Band1BoxCap560050_20))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560050_21)
            (.leaf leaf_relativeHlawka320Band1BoxCap560050_22)))))
    (.leaf leaf_relativeHlawka320Band1BoxCap560050_23)

private def supportIndex_relativeHlawka320Band1BoxCap560050 {n : ℕ} (start : ℕ) (h : start+n≤150)
    (j : Fin n) : Fin 150 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560050_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560050.support (supportIndex_relativeHlawka320Band1BoxCap560050 0 (by decide) j)).witness).Valid supportGridRelative261d80n64 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560050_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560050.support (supportIndex_relativeHlawka320Band1BoxCap560050 64 (by decide) j)).witness).Valid supportGridRelative261d80n64 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560050_through150 : ∀ j : Fin 22, ((model_relativeHlawka320Band1BoxCap560050.support (supportIndex_relativeHlawka320Band1BoxCap560050 128 (by decide) j)).witness).Valid supportGridRelative261d80n64 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560050 : ∀ j, ((model_relativeHlawka320Band1BoxCap560050.support j).witness).Valid supportGridRelative261d80n64 (261/181:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560050 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560050_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560050 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560050_through128 a
    rwa [hEq] at hValid
  by_cases ht150 : j.val<150
  · let a : Fin 22 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560050 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560050_through150 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560050_0_valid : leaf_relativeHlawka320Band1BoxCap560050_0.Valid model_relativeHlawka320Band1BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560050_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_1_valid : leaf_relativeHlawka320Band1BoxCap560050_1.Valid model_relativeHlawka320Band1BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560050_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_2_valid : leaf_relativeHlawka320Band1BoxCap560050_2.Valid model_relativeHlawka320Band1BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560050_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_3_valid : leaf_relativeHlawka320Band1BoxCap560050_3.Valid model_relativeHlawka320Band1BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560050_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_4_valid : leaf_relativeHlawka320Band1BoxCap560050_4.Valid model_relativeHlawka320Band1BoxCap560050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560050_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_5_valid : leaf_relativeHlawka320Band1BoxCap560050_5.Valid model_relativeHlawka320Band1BoxCap560050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560050_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_6_valid : leaf_relativeHlawka320Band1BoxCap560050_6.Valid model_relativeHlawka320Band1BoxCap560050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560050_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_7_valid : leaf_relativeHlawka320Band1BoxCap560050_7.Valid model_relativeHlawka320Band1BoxCap560050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560050_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_8_valid : leaf_relativeHlawka320Band1BoxCap560050_8.Valid model_relativeHlawka320Band1BoxCap560050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560050_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_9_valid : leaf_relativeHlawka320Band1BoxCap560050_9.Valid model_relativeHlawka320Band1BoxCap560050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560050_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_10_valid : leaf_relativeHlawka320Band1BoxCap560050_10.Valid model_relativeHlawka320Band1BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560050_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_11_valid : leaf_relativeHlawka320Band1BoxCap560050_11.Valid model_relativeHlawka320Band1BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560050_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_12_valid : leaf_relativeHlawka320Band1BoxCap560050_12.Valid model_relativeHlawka320Band1BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560050_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_13_valid : leaf_relativeHlawka320Band1BoxCap560050_13.Valid model_relativeHlawka320Band1BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560050_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_14_valid : leaf_relativeHlawka320Band1BoxCap560050_14.Valid model_relativeHlawka320Band1BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560050_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_15_valid : leaf_relativeHlawka320Band1BoxCap560050_15.Valid model_relativeHlawka320Band1BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560050_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_16_valid : leaf_relativeHlawka320Band1BoxCap560050_16.Valid model_relativeHlawka320Band1BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560050_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_17_valid : leaf_relativeHlawka320Band1BoxCap560050_17.Valid model_relativeHlawka320Band1BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560050_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_18_valid : leaf_relativeHlawka320Band1BoxCap560050_18.Valid model_relativeHlawka320Band1BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560050_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_19_valid : leaf_relativeHlawka320Band1BoxCap560050_19.Valid model_relativeHlawka320Band1BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560050_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_20_valid : leaf_relativeHlawka320Band1BoxCap560050_20.Valid model_relativeHlawka320Band1BoxCap560050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560050_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_21_valid : leaf_relativeHlawka320Band1BoxCap560050_21.Valid model_relativeHlawka320Band1BoxCap560050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560050_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_22_valid : leaf_relativeHlawka320Band1BoxCap560050_22.Valid model_relativeHlawka320Band1BoxCap560050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560050_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560050_23_valid : leaf_relativeHlawka320Band1BoxCap560050_23.Valid model_relativeHlawka320Band1BoxCap560050 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560050) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560050_23 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560050 : tree_relativeHlawka320Band1BoxCap560050.Valid model_relativeHlawka320Band1BoxCap560050 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560050_0_valid,leaf_relativeHlawka320Band1BoxCap560050_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560050_2_valid,leaf_relativeHlawka320Band1BoxCap560050_3_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560050_4_valid,leaf_relativeHlawka320Band1BoxCap560050_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560050_6_valid,leaf_relativeHlawka320Band1BoxCap560050_7_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560050_8_valid,leaf_relativeHlawka320Band1BoxCap560050_9_valid⟩⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560050_10_valid,leaf_relativeHlawka320Band1BoxCap560050_11_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560050_12_valid,leaf_relativeHlawka320Band1BoxCap560050_13_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560050_14_valid,leaf_relativeHlawka320Band1BoxCap560050_15_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560050_16_valid,leaf_relativeHlawka320Band1BoxCap560050_17_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560050_18_valid,leaf_relativeHlawka320Band1BoxCap560050_19_valid⟩,leaf_relativeHlawka320Band1BoxCap560050_20_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560050_21_valid,leaf_relativeHlawka320Band1BoxCap560050_22_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560050_23_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560050 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560050.orders model_relativeHlawka320Band1BoxCap560050.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560050,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560050.orders model_relativeHlawka320Band1BoxCap560050.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560050.orders model_relativeHlawka320Band1BoxCap560050.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560050.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560050_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560050.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560050.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560050,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560050.signs i (model_relativeHlawka320Band1BoxCap560050.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560050 p (13/4 : ℝ) (261/80:ℚ) (261/181:ℚ) supportGridRelative261d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative261d80n64,support_relativeHlawka320Band1BoxCap560050,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560050 valid_relativeHlawka320Band1BoxCap560050
private def cap_relativeHlawka320Band1BoxCap560051_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560051_2_valid : cap_relativeHlawka320Band1BoxCap560051_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560051_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560051 : ChartReplay 64 56 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative261d80n64 (by decide) (261/181:ℚ) 3287857929354327322606320284998817853262553976733330659240754455115903601363414640003567162165480813112877026160021646741298645068288526118280047406365727630199679386929935005782400888952015399490846504336768514478786228640942539744147906433421269484127653860169791713661629489341741234219217164734820867439832391658124878544057992712451325063222475960844775245609173326282434471209435997583597627141231173178429885951646524893591494460750794893493015283845228140287105405868519851989430079434846108108310070033726141145810410067858898797687772891130903555519217963186484891679395904403488184778455179348253832842916205102917298787110909225582911787686382510102065444031953366797188118916063568551141820646241533411791444226235215607945641530548937853006034047784593977619326486615611976710214687267455843361549822665000015233474259380028679761661264079860944518629771863312122286421763299081386620196201133758329462237120109527666260441176212480530942359413701423983675448588694147403731356414068278921622605277386254975585356979497255944791659246054100151807217465736135164488574444067121094646576568051573616804613282574747177889156460521184635920180082254972844868114414143837934672282355179727907529661342144137632638309652591045592483025903017031068495611996984954174638605234457196181354405655235690517004385378145191041098202676531142567847912511482186350839034370806321397331899848356498582986524849424257194425761997433413088087477622837519 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560050_3,cap_relativeHlawka320Band1BoxCap560050_0,cap_relativeHlawka320Band1BoxCap560051_2,cap_relativeHlawka320Band1BoxCap560050_2,cap_relativeHlawka320Band1BoxCap560050_4,cap_relativeHlawka320Band1BoxCap560050_1,cap_relativeHlawka320Band1BoxCap560050_5,cap_relativeHlawka320Band1BoxCap560050_7,cap_relativeHlawka320Band1BoxCap560050_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560051_0 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3547524592909420487563182173866234862414820766635727999465389950338522917746189971662607117995004295208240578098829583950250879263823372107741779137172672313045214028962787485306008525946461274256682082354596074405118715791859381860766260891189504 (-2042961176908159697/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560051_1 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3547266467819459977181286145129715952453559756179651470213421224626863787310451695055751937776942640679331721833084731289379649382852141471699159972275025398279001760508255289414796107776324307666296567221349740707490754076768047835382741547057408 (-2042812531176861063/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560051_2 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3539735153892972922658372085564989456162316428769465817576612394162672181033143264521536639446146725591801075993308222885041559220022218686762840252775177536298700886267455101027279625376857307965132305996709886717275944306567017453131524393455744 (-2038475376106038629/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560051_3 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3547355261808528573909676381935529511124078275387723559323807258866873796893633217527635652796804181547331240874036763463020108591145235789999878605515665187828114598458088570728493730854449170980387402437477869118543387286634268887040341722759426 (-255357956555221049/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560051_4 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3546308070979389857006928734596663058985969143733555127632917263908036070061777064685130880242842008049322496704941406206695354231464998699614487715846575622199113911049857419300630373269146692764382047301400373076057909806346051100717852647457026 (-2042260590409412901/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560051_5 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3546046924445389789929129869711441932089894324044221153395154976405093934877822183653202540659077622969102446757049949010473210758341288881735851387740002844959870619917558730980121127849300745349571979232483713699229866458797318873275206866272514 (-2042110253980553679/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560051_6 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3546052081737802632881844404167150766863514564186762069312990250612685590146955336545662569945451448809819474358322219465841351141628838536287856279383546837899802824888033299330786937436490123802580743035671624372554882595290877222363377210884226 (-2042113234280967369/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560051_7 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3547001726808929756235640994352380192734167376989800808111564887361799713123487705858635171139491275127513726017407717275512140100507043906991191691013334040518437146946421350702961365280580287450243689630371269007849360991727385928132236077662472 (-2042660096577498879/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560051_8 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3544034877137200275415794629889055846976043501352538765621462027960621809260828408843916355448628435925800532873898500791253730300355529418808079586319360465009225993572045160264565167815375015890848318723334441068737385733560267263753739389075712 (-510237879253726563/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560051_9 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3546108030546403734127751586090120720493886304254442794874144776969717900300208485539155518933458942297346316187104450204931928988128537443937183824505867018953283719798839167414184015064797269995946909667320966066270357734443686540545579414683904 (-2042145432557936427/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560051_10 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3545160573417513562939254046830204943272650323145769429588075741993587375109018921938950672389415450516523306106466403773947483721806966142915786850404750857052539979890207133220344040846929154134590217174744879233722145572507289638970391685484672 (-510399945496115149/125000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560051 : ChartTree 56 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560051_0)
          (.leaf leaf_relativeHlawka320Band1BoxCap560051_1))
        (.leaf leaf_relativeHlawka320Band1BoxCap560051_2))
      (.split 0 true
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560051_3)
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560051_4)
            (.leaf leaf_relativeHlawka320Band1BoxCap560051_5)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560051_6)))
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560051_7)
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560051_8)
          (.leaf leaf_relativeHlawka320Band1BoxCap560051_9))
        (.leaf leaf_relativeHlawka320Band1BoxCap560051_10)))

private theorem support_relativeHlawka320Band1BoxCap560051 : ∀ j, ((model_relativeHlawka320Band1BoxCap560051.support j).witness).Valid supportGridRelative261d80n64 (261/181:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band1BoxCap560051_0_valid : leaf_relativeHlawka320Band1BoxCap560051_0.Valid model_relativeHlawka320Band1BoxCap560051 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560051) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560051_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560051_1_valid : leaf_relativeHlawka320Band1BoxCap560051_1.Valid model_relativeHlawka320Band1BoxCap560051 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560051) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560051_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560051_2_valid : leaf_relativeHlawka320Band1BoxCap560051_2.Valid model_relativeHlawka320Band1BoxCap560051 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560051) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560051_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560051_3_valid : leaf_relativeHlawka320Band1BoxCap560051_3.Valid model_relativeHlawka320Band1BoxCap560051 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560051) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560051_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560051_4_valid : leaf_relativeHlawka320Band1BoxCap560051_4.Valid model_relativeHlawka320Band1BoxCap560051 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560051) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560051_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560051_5_valid : leaf_relativeHlawka320Band1BoxCap560051_5.Valid model_relativeHlawka320Band1BoxCap560051 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560051) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560051_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560051_6_valid : leaf_relativeHlawka320Band1BoxCap560051_6.Valid model_relativeHlawka320Band1BoxCap560051 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560051) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560051_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560051_7_valid : leaf_relativeHlawka320Band1BoxCap560051_7.Valid model_relativeHlawka320Band1BoxCap560051 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560051) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560051_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560051_8_valid : leaf_relativeHlawka320Band1BoxCap560051_8.Valid model_relativeHlawka320Band1BoxCap560051 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560051) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560051_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560051_9_valid : leaf_relativeHlawka320Band1BoxCap560051_9.Valid model_relativeHlawka320Band1BoxCap560051 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560051) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560051_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560051_10_valid : leaf_relativeHlawka320Band1BoxCap560051_10.Valid model_relativeHlawka320Band1BoxCap560051 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560051) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560051_10 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560051 : tree_relativeHlawka320Band1BoxCap560051.Valid model_relativeHlawka320Band1BoxCap560051 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560051_0_valid,leaf_relativeHlawka320Band1BoxCap560051_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560051_2_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560051_3_valid,⟨leaf_relativeHlawka320Band1BoxCap560051_4_valid,leaf_relativeHlawka320Band1BoxCap560051_5_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560051_6_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560051_7_valid,⟨⟨leaf_relativeHlawka320Band1BoxCap560051_8_valid,leaf_relativeHlawka320Band1BoxCap560051_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560051_10_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560051 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560051.orders model_relativeHlawka320Band1BoxCap560051.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560051,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560051.orders model_relativeHlawka320Band1BoxCap560051.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560051.orders model_relativeHlawka320Band1BoxCap560051.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560051.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560050_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560051_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_6_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560051.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560051.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560051,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560051.signs i (model_relativeHlawka320Band1BoxCap560051.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560051 p (13/4 : ℝ) (261/80:ℚ) (261/181:ℚ) supportGridRelative261d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative261d80n64,support_relativeHlawka320Band1BoxCap560051,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560051 valid_relativeHlawka320Band1BoxCap560051
private def model_relativeHlawka320Band1BoxCap560052 : ChartReplay 64 60 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative261d80n64 (by decide) (261/181:ℚ) 120158022958853149599697727279736972199693849719868260698261713909223244863194984346617955739224198193135004604668486590866616870972027896820998552970378123935768462633006111725292753478472327514487169082459714660427726833501375080604709747957856703212583274012560012656427644339622193710194129736101642812240610600196745943668390381774912045813893554853021135650019885066087890630564752471781925296949205556205614773602137010343043620349523900820764783467473297258786788378469817307297396980792507224414488098759521299705285747157664140310661740677899098599696358527713795350866353874920137798796719374509858706125968072700983341797967578345996503068910525862264640348248078166575570297204588024265083634667448855192671841387794832748697987563760820472130098034614247225725739057975322231355993239194178957143879368535154921241463252722293505743379155983065182445161937542429867370999199268943380691712801934549118861290190594807181514122720372062748173606857255688284443130918684008260083037662543596894724394642254935716970903574469540817910838029649566258065678383110634985472606508805525689704334489886824694370192951149275844305489378201691205086350925747899487399967479021795282869437462802861569940306077042760828808037962687580852503873779488473105812227606535523118779404913573614257848256615255625433079571544767596652467489914298720179732742969728987844667617513427997058677969804708535960635459441647014686359899493394078043764188313674880938365885834351871366562979869576715988616015517528754710240894938148309330187353487310000640766067140 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560050_3,cap_relativeHlawka320Band1BoxCap560050_0,cap_relativeHlawka320Band1BoxCap560051_2,cap_relativeHlawka320Band1BoxCap560050_1,cap_relativeHlawka320Band1BoxCap560050_7,cap_relativeHlawka320Band1BoxCap560050_4,cap_relativeHlawka320Band1BoxCap560050_6,cap_relativeHlawka320Band1BoxCap560050_2,cap_relativeHlawka320Band1BoxCap560050_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560052_0 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 3546130873705222586399257999243387515681035544904764191940109495425976067920875354363578710208831852723975782792895153229329837537303722551289244224254351922276726077129931878679245853394980890412739977955944303536149477685915121902342082126499969 (-127634910841638573/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560052_1 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 3544387578634995197514961509774408247298982054509838250647365219837418938187270229194502894430735773599054394228415276893392481972014237794267264890770545177957064525286896347257589691203427603680836782137351691427135619314143855011337996711927937 (-408230932247253/100000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560052_2 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 3532579540904689169179079859782478645834220959657516247635329951937944411592314177060125121951351970337885361468171020031762062811581613066796593139940443336269908413906530028387167065331474332064785727105400194488506674941617086358183285982867585 (-2034354618546686127/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560052_3 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 3547255580202143483041995306552568920110682029628357849457941020415169902990322850821083097285238146335466759184798745412859756740110139958341665323125218503011876415597175598596703161059131019724661468482285507132604286314420056861860502490030209 (-1021403131584002571/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560052_4 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 3547390503306684098513594132128425615984894832108255303196183063461217680015928995950262386588409722345025690502043933392976285972598485038899086333345293763928629322608463531808716821235852529272931610206473474159106541904371063854681507410182407 (-1021442000216351709/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560052_5 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 3546260170672585364852780954977789456223106063127897156991806853187171372444622890155953564646527995443120763873960573459808516760705289609716513517777035508604061074266177609094273369502083308993796799812000728831956792852239676636605452214567175 (-2042233060951132329/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560052_6 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 3547537616375109019639318847710657438908591827699847687874890215635076543706293393036639849202345185768838641522630958616511076650415543076656792186374655441883957234683242025609477291376683040454773502533819669118432038484263393928083920568500354 (-2042968713158007621/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560052_7 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 3546646238289476249033470388004148813585743585216820765572844357936245921539124954465992271413675263483767653113118862997366134108702203571699287308796288411356171083931788061838393316043796658619491933850936218049503512576133569359811937126547717 (-2042455392322220073/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560052_8 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 3547220833595684925963486278044239293319671142703332879649528831340496769801830955500010258342918458987402244671400166325047044840155568598631719655398990022369815410983429384415143686128668101215444389267750539692033150199538102317946549351710983 (-2042786266524231471/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560052_9 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 3541046929451054052765041926298361267504555125720232778379496641234630735012749134025397443129395456531273734756456107951712222554210521446699607081109393597979928724927790711206635034202273200855813468188730508262132456105861278151599233101803651 (-509807699272731063/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560052_10 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 3547037124588673052032401162986854295293771909265098477566175423294204639467399453690700851591549343816558066947182851735300684502384416519190337605340744866106852498559603643742915616654449259223752336961554387907811007758989988202512718233030786 (-653657749108893/160000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560052_11 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 3546241338741198266580242624831228203466438562934626510323752400317768721636036264215829769070338051517335058326609578596397753105654063370871570812755109919547206200045036172115059741197563029639548956130985123857437955813505628438650158814822661 (-255277771329748863/62500000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560052 : ChartTree 60 9 :=
  .split 0 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560052_0)
          (.leaf leaf_relativeHlawka320Band1BoxCap560052_1))
        (.leaf leaf_relativeHlawka320Band1BoxCap560052_2))
      (.leaf leaf_relativeHlawka320Band1BoxCap560052_3))
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560052_4)
            (.leaf leaf_relativeHlawka320Band1BoxCap560052_5))
          (.leaf leaf_relativeHlawka320Band1BoxCap560052_6))
        (.leaf leaf_relativeHlawka320Band1BoxCap560052_7))
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560052_8)
            (.leaf leaf_relativeHlawka320Band1BoxCap560052_9))
          (.leaf leaf_relativeHlawka320Band1BoxCap560052_10))
        (.leaf leaf_relativeHlawka320Band1BoxCap560052_11)))

private theorem support_relativeHlawka320Band1BoxCap560052 : ∀ j, ((model_relativeHlawka320Band1BoxCap560052.support j).witness).Valid supportGridRelative261d80n64 (261/181:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band1BoxCap560052_0_valid : leaf_relativeHlawka320Band1BoxCap560052_0.Valid model_relativeHlawka320Band1BoxCap560052 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560052) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560052_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560052_1_valid : leaf_relativeHlawka320Band1BoxCap560052_1.Valid model_relativeHlawka320Band1BoxCap560052 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560052) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560052_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560052_2_valid : leaf_relativeHlawka320Band1BoxCap560052_2.Valid model_relativeHlawka320Band1BoxCap560052 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560052) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560052_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560052_3_valid : leaf_relativeHlawka320Band1BoxCap560052_3.Valid model_relativeHlawka320Band1BoxCap560052 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560052) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560052_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560052_4_valid : leaf_relativeHlawka320Band1BoxCap560052_4.Valid model_relativeHlawka320Band1BoxCap560052 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560052) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560052_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560052_5_valid : leaf_relativeHlawka320Band1BoxCap560052_5.Valid model_relativeHlawka320Band1BoxCap560052 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560052) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560052_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560052_6_valid : leaf_relativeHlawka320Band1BoxCap560052_6.Valid model_relativeHlawka320Band1BoxCap560052 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560052) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560052_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560052_7_valid : leaf_relativeHlawka320Band1BoxCap560052_7.Valid model_relativeHlawka320Band1BoxCap560052 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560052) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560052_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560052_8_valid : leaf_relativeHlawka320Band1BoxCap560052_8.Valid model_relativeHlawka320Band1BoxCap560052 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560052) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560052_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560052_9_valid : leaf_relativeHlawka320Band1BoxCap560052_9.Valid model_relativeHlawka320Band1BoxCap560052 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560052) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560052_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560052_10_valid : leaf_relativeHlawka320Band1BoxCap560052_10.Valid model_relativeHlawka320Band1BoxCap560052 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560052) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560052_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560052_11_valid : leaf_relativeHlawka320Band1BoxCap560052_11.Valid model_relativeHlawka320Band1BoxCap560052 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560052) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560052_11 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560052 : tree_relativeHlawka320Band1BoxCap560052.Valid model_relativeHlawka320Band1BoxCap560052 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560052_0_valid,leaf_relativeHlawka320Band1BoxCap560052_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560052_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560052_3_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560052_4_valid,leaf_relativeHlawka320Band1BoxCap560052_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560052_6_valid⟩,leaf_relativeHlawka320Band1BoxCap560052_7_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560052_8_valid,leaf_relativeHlawka320Band1BoxCap560052_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560052_10_valid⟩,leaf_relativeHlawka320Band1BoxCap560052_11_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560052 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560052.orders model_relativeHlawka320Band1BoxCap560052.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560052,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560052.orders model_relativeHlawka320Band1BoxCap560052.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560052.orders model_relativeHlawka320Band1BoxCap560052.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560052.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560050_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560051_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560050_5_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560052.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560052.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560052,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560052.signs i (model_relativeHlawka320Band1BoxCap560052.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560052 p (13/4 : ℝ) (261/80:ℚ) (261/181:ℚ) supportGridRelative261d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative261d80n64,support_relativeHlawka320Band1BoxCap560052,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560052 valid_relativeHlawka320Band1BoxCap560052
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(261/80 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560050 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560051 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560052 p ha hb X h he ht

#print axioms solution
