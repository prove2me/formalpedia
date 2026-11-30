-- Prove2me | solution 1 for Hlawka350.advB2Span11p18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:37:11.780279+00:00
-- url     : https://prove2.me/submissions/d792e742-9f08-435c-8311-762762be137b

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB2Span11N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10215844689665, 10215844689668), (10432946153773, 10432946153776), (10651292501080, 10651292501083),
  (10870872129182, 10870872129185), (11091673713336, 11091673713339), (11313686195878, 11313686195881), (11536898776187, 11536898776190),
  (11761300901166, 11761300901169), (11986882256197, 11986882256200), (12213632756554, 12213632756557), (12441542539229, 12441542539232),
  (12670601955163, 12670601955166), (12900801561840, 12900801561843), (13132132116235, 13132132116238), (13364584568090, 13364584568093),
  (13598150053498, 13598150053501), (13832819888778, 13832819888781), (14068585564628, 14068585564631), (14305438740529, 14305438740532),
  (14543371239404, 14543371239407), (14782375042504, 14782375042507), (15022442284503, 15022442284506), (15263565248820, 15263565248823),
  (15505736363116, 15505736363119), (15748948194989, 15748948194992), (15993193447842, 15993193447845), (16238464956915, 16238464956918),
  (16484755685478, 16484755685481), (16732058721175, 16732058721178), (16980367272505, 16980367272508), (17229674665448, 17229674665451),
  (17479974340211, 17479974340214), (17731259848104, 17731259848107), (17983524848528, 17983524848531), (18236763106078, 18236763106081),
  (18490968487748, 18490968487751), (18746134960243, 18746134960246), (19002256587386, 19002256587389), (19259327527610, 19259327527613),
  (19517342031552, 19517342031555), (19776294439718, 19776294439721), (20036179180235, 20036179180238), (20296990766683, 20296990766686),
  (20558723795991, 20558723795994), (20821372946413, 20821372946416), (21084932975566, 21084932975569), (21349398718535, 21349398718538),
  (21614765086042, 21614765086045), (21881027062666, 21881027062669), (22148179705132, 22148179705135), (22416218140642, 22416218140645),
  (22685137565273, 22685137565276), (22954933242409, 22954933242412), (23225600501235, 23225600501238), (23497134735272, 23497134735275),
  (23769531400952, 23769531400955), (24042786016248, 24042786016251), (24316894159331, 24316894159334), (24591851467279, 24591851467282),
  (24867653634816, 24867653634819), (25144296413093, 25144296413096), (25421775608499, 25421775608502), (25700087081514, 25700087081517),
  (25979226745585, 25979226745588)
]

def supportGridAdverse375BLowerB2Span11N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB2Span11N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB2Span11N64 : supportGridAdverse375BLowerB2Span11N64.Valid (73/53:ℚ) (73/53:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

section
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (18/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (265407583517/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (722648454239/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1515407583517/1250000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1515407583517/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(18/5:ℚ)) ⟨1515407583517, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6784278788307/5000000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6784278788307/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(18/5:ℚ)) ⟨6784278788307, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (18/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(32779/25000:ℚ),(50721/25000:ℚ),(368499/500000:ℚ),(265407583517/1250000000000:ℚ),(722648454239/5000000000000:ℚ)⟩
private def cap_adv350B2Span11_46_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_46_0_valid : cap_adv350B2Span11_46_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_46_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_46_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(376919/50000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_46_1_valid : cap_adv350B2Span11_46_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_46_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_46_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(376919/50000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_46_2_valid : cap_adv350B2Span11_46_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_46_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_46_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2453781729917/2500000000000:ℚ),(8148761/100000000:ℚ),(750169/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_46_3_valid : cap_adv350B2Span11_46_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_46_3) (p:=(18/5:ℚ)) (caps:=![⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_46_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(981512693377/1000000000000:ℚ),(4430399/100000000:ℚ),(8148761/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_46_4_valid : cap_adv350B2Span11_46_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_46_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_46_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(981512693377/1000000000000:ℚ),(8148761/100000000:ℚ),(4430399/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_46_5_valid : cap_adv350B2Span11_46_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_46_5) (p:=(18/5:ℚ)) (caps:=![⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_46_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_46_6_valid : cap_adv350B2Span11_46_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_46_6) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_46_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(19006957/50000000:ℚ),(10187681/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_46_7_valid : cap_adv350B2Span11_46_7.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_46_7) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_46_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21232607/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_46_8_valid : cap_adv350B2Span11_46_8.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_46_8) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_46_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_46_9_valid : cap_adv350B2Span11_46_9.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_46_9) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_46_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_46_10_valid : cap_adv350B2Span11_46_10.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_46_10) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_46_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_46_11_valid : cap_adv350B2Span11_46_11.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_46_11) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_46 : ChartReplay 64 50 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 5497806603855663376423538124562529795740646358600771414964231098217925170656205082060320542800764771786110578958521478186891877109001369041267593738850870303387993060409107792463687715642434078483046852429215136885335903238857464780415474854719062619493132281831495898073902578412591098390074878128243186576036017638872939158441166943886608464084473415947630480534085347447313478198969015116808615351910370875035093820832106664261940404330442379503394902357663930554898248779037956439578064682571491319461215738368819188219036092342891832713748386035400411880698417591270666006756666531097425498906253561371111372072895914006578211971343036472477269616927069716004447494326672573244156513200304426429851568063879065903708126088653933446432235103438534087281280736400728290706168862039014358506285264691109452704082838855435850633288175263886389420744037036012089530111169403944930850004141322070446131862121137053745703665257695859413137868342185609596498493760270704543045801019029442031087099546999386068325600382961312344113434964746264931772108362349082671788791903594439214634650447460206668232620864356246819976244284646034988574064212518705879967681117288749217994958266372307077889730928686796003243578693742744549380591550893828694187675866323348167195581707607518055514860303001356167 j.val
  caps := ![cap_adv350B2Span11_46_0,cap_adv350B2Span11_46_1,cap_adv350B2Span11_46_2,cap_adv350B2Span11_46_3,cap_adv350B2Span11_46_4,cap_adv350B2Span11_46_5,cap_adv350B2Span11_46_6,cap_adv350B2Span11_46_7,cap_adv350B2Span11_46_8,cap_adv350B2Span11_46_9,cap_adv350B2Span11_46_10,cap_adv350B2Span11_46_11]
  extra := asRow 0 0

private def leaf_adv350B2Span11_46_0 : ReplayLeaf 50 12 := (decodeReplayLeaf 16 4218800247834936381694663324694865081819757389196976539521694017330893677081545184734231646895770773449428805512675730374192778966782964149117148016836936068106424440280734583282402789047989709805103428620134172937014093046802012671477168205054208 (-607384465569556641/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_46_1 : ReplayLeaf 50 12 := (decodeReplayLeaf 16 4196418822968592993921976541759798677254502947899400794988470427609207121108660078504774800919126484834855013921088102003935320359537307395417637515173697067601449989784401860236925318044275816472286071149622808800111592479179440799260692479447296 (-1208324364910280478063/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_46_2 : ReplayLeaf 50 12 := (decodeReplayLeaf 16 4079557780664147993879776070283405842943088960749255535701363389327081842539511048151960770355629973053597931839776102089961974844502939607549762769562749976431385884396662777700837294240948833036393513723420945635010733909252471057203034676564098 (-234935037169855947/50000000000000000:ℚ) true)
private def leaf_adv350B2Span11_46_3 : ReplayLeaf 50 12 := (decodeReplayLeaf 16 4182180267930570536135848804944723654484581153552423590134854339742847136504745874193083631510179231537667802003176592264035728954467509272853058376963821246458582281549550221795120293174018887589870005830824244356971542876950501830763975214940288 (-1204224489258042363/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_46_4 : ReplayLeaf 50 12 := (decodeReplayLeaf 16 3734840943635861166733118079091862035019762113405949689630622682661923494773786678924080275588130188691605754184448108619363222482851609315187685240788220442827195903373105326865785525961830727829379751417660726530260172088567549419040553154203776 (-1075416800444965743/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_46_5 : ReplayLeaf 50 12 := (decodeReplayLeaf 16 4081339442864294711268172014889442155244418306176682205068466229342708839618303515297113279085611590190832634061003777250474063125274766340297718519316923357485289940401236705975607746971053707526726643071889413736707795956202939807079520877891848 (-1175188194834889377147/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_46_6 : ReplayLeaf 50 12 := (decodeReplayLeaf 16 4171490971949899641726880797286144871094011391913531898840078860290842692822293568979853241711017073405861736573600807256740139645366271467928391774836223360118113128252294071931506579102714605497429248061719139835492636288012255978099827393036810 (-75071661922800189/15625000000000000:ℚ) true)
private def leaf_adv350B2Span11_46_7 : ReplayLeaf 50 12 := (decodeReplayLeaf 16 4211775781146143314310629063528942272568437684290214655311021243087458710326829687455299572967848922723186533770050559054176954294350366274423306339295104770058016656784662873898199413709650314140787808542899747005228626417659334149355710279671936 (-1212746270790702651/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_46_8 : ReplayLeaf 50 12 := (decodeReplayLeaf 16 4082829405479935527149623080083975310683055325833847135422885647294631933721311266123323244229642597742611032027618062393192762755147029275138306147274234796623411780587697130769385708059000592947421926517612446511707793577047199038580030450917504 (-1175617210957717197/250000000000000000:ℚ) true)

private def tree_adv350B2Span11_46 : ChartTree 50 12 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 1 false
              (.split 2 true
                (.split 2 false
                  (.leaf leaf_adv350B2Span11_46_0)
                  (.leaf leaf_adv350B2Span11_46_1))
                (.leaf leaf_adv350B2Span11_46_2))
              (.leaf leaf_adv350B2Span11_46_3))
            (.leaf leaf_adv350B2Span11_46_4))
          (.leaf leaf_adv350B2Span11_46_5))
        (.leaf leaf_adv350B2Span11_46_6))
      (.leaf leaf_adv350B2Span11_46_7))
    (.leaf leaf_adv350B2Span11_46_8)

private theorem support_adv350B2Span11_46 : ∀ j, ((model_adv350B2Span11_46.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_46_0_valid : leaf_adv350B2Span11_46_0.Valid model_adv350B2Span11_46 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_46) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv350B2Span11_46_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_46_1_valid : leaf_adv350B2Span11_46_1.Valid model_adv350B2Span11_46 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_46) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B2Span11_46_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_46_2_valid : leaf_adv350B2Span11_46_2.Valid model_adv350B2Span11_46 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_46) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B2Span11_46_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_46_3_valid : leaf_adv350B2Span11_46_3.Valid model_adv350B2Span11_46 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_46) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 false true) leaf_adv350B2Span11_46_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_46_4_valid : leaf_adv350B2Span11_46_4.Valid model_adv350B2Span11_46 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_46) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv350B2Span11_46_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_46_5_valid : leaf_adv350B2Span11_46_5.Valid model_adv350B2Span11_46 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B2Span11_46_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_46_6_valid : leaf_adv350B2Span11_46_6.Valid model_adv350B2Span11_46 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_46) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B2Span11_46_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_46_7_valid : leaf_adv350B2Span11_46_7.Valid model_adv350B2Span11_46 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_46) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350B2Span11_46_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_46_8_valid : leaf_adv350B2Span11_46_8.Valid model_adv350B2Span11_46 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_46) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B2Span11_46_8 (by decide +kernel)

private theorem valid_adv350B2Span11_46 : tree_adv350B2Span11_46.Valid model_adv350B2Span11_46 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_46_0_valid,leaf_adv350B2Span11_46_1_valid⟩,leaf_adv350B2Span11_46_2_valid⟩,leaf_adv350B2Span11_46_3_valid⟩,leaf_adv350B2Span11_46_4_valid⟩,leaf_adv350B2Span11_46_5_valid⟩,leaf_adv350B2Span11_46_6_valid⟩,leaf_adv350B2Span11_46_7_valid⟩,leaf_adv350B2Span11_46_8_valid⟩

theorem middlePrimal_replay_adv350B2Span11_46 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_46.orders model_adv350B2Span11_46.signs := by
    simpa only [model_adv350B2Span11_46,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_46.orders model_adv350B2Span11_46.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_46.orders model_adv350B2Span11_46.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_46.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_46_0_valid
    · exact cap_adv350B2Span11_46_1_valid
    · exact cap_adv350B2Span11_46_2_valid
    · exact cap_adv350B2Span11_46_3_valid
    · exact cap_adv350B2Span11_46_4_valid
    · exact cap_adv350B2Span11_46_5_valid
    · exact cap_adv350B2Span11_46_6_valid
    · exact cap_adv350B2Span11_46_7_valid
    · exact cap_adv350B2Span11_46_8_valid
    · exact cap_adv350B2Span11_46_9_valid
    · exact cap_adv350B2Span11_46_10_valid
    · exact cap_adv350B2Span11_46_11_valid
  have hExtra : model_adv350B2Span11_46.extra.eval (chartPoint p X)≤model_adv350B2Span11_46.extra.bound := by
    simp only [model_adv350B2Span11_46,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_46.signs i (model_adv350B2Span11_46.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_46 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_46,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_46 valid_adv350B2Span11_46
private def cap_adv350B2Span11_47_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_47_2_valid : cap_adv350B2Span11_47_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_47_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_47_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6779395183953/10000000000000:ℚ),(913451/2500000:ℚ),(913451/2500000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_47_6_valid : cap_adv350B2Span11_47_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_47_6) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_47 : ChartReplay 64 48 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 2261791384325568472604168709166997320232189147894121410986596890868819851555919047041621356693123696003800467709812817671769065612756952144930242294526930877524841456820513297184857573213209367021091711200165464899758531348589966799484951504042959838673473858996647273369047821686619626179239669250606873122519838606120309491133661611391550104363540848808341446718423831957078538340459572106466357248980501736262153251926667606353819915300117780019124639840685972852116043300798042620209714396578208367194753902063895092032743912193899945905160374783637127932289528086536492553641623176539470493916173837416370924837274999841088023607755869348131721504718305211770567925409016629903303053229287686669664100038707184369833741454830128338254180936545314126298354031073257370061905795931733929438536626376364277372361851045459314004994989311658156561941344315291679994802671195437203124192924814570016578087273082231153055877717233275504063985987411961131754086579873375525731240868093963395500805628820017531831889584263730685755919325503043703145177891461485403544302345374434573421622788298778626724571827781426082517346384018031717858722813497826761905913922054607239253456618152669823542747850431733166518199945831407149620758381380760427968 j.val
  caps := ![cap_adv350B2Span11_46_6,cap_adv350B2Span11_46_0,cap_adv350B2Span11_47_2,cap_adv350B2Span11_46_9,cap_adv350B2Span11_46_7,cap_adv350B2Span11_46_10,cap_adv350B2Span11_47_6,cap_adv350B2Span11_46_11]
  extra := asRow 0 0

private def leaf_adv350B2Span11_47_0 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 4215528180221314676893905641627755248730979123257086101867185858530172388589319051939603693217684896473494769302794160553264353555375247625253969569760649561144050986415855081464927670113873010549244739353611368645181503867248941921021503353626754 (-1213826753105093307/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_47_1 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 4073140650274304588481644603648730546825149120147539460299684590643338599816875420783506443844195478326392149727005274349292942099762903508066660914093517595786015656938002898293218654659199571131735338509741317276672379876749141761181836511600770 (-458135723061303/97656250000000:ℚ) true)
private def leaf_adv350B2Span11_47_2 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 4130871642013962177291640442552587343693814036433704434905367932699335141287860315539985438376598990714108158022852769898167033169744117362157723160144977663058178067272406441356552821592676087485049164147481219254152303425276964716933711378452609 (-594725295568146459/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_47_3 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 4179845056344768501299645190546564533973886452161435849952794800266284493499176116424973793640254902376539276608169233277582890259569291587745477629089795858211869522352022692455721012231469869458323192446393858716015374248374605277759036659019905 (-1207659807684634947/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_47_4 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3207031604414255869130079650268455536293921800468464341012369723100458026058650614335562737748644160561221931090778037426275640946589349568679073743768098415556025054185623939155738825425339990626054424678458728133427665285282363983245113875382401 (-23795339920698417/5000000000000000:ℚ) true)
private def leaf_adv350B2Span11_47_5 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 4183944400545900613245321837084958618151682983730475648637405515871321263510949036080475539234465721291581021935773170877145691198192477130850358988356478399491756701775373129943214224189644720246112573141380268674784048651799420824102131547263107 (-602366231776025218917/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_47_6 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3759372230124317975605108651849619074310255841713324324370845423116769532275437612950114390771511402113600730078556049168037059950679788963045954156876445404137129021544063705664532779917519043267326731971198471152636125786783279652522031522410627 (-2396020437273686589501/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_47_7 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3019186006089136136120687689122685755273403604568018718618595419566548775925397528576760553403357607015117700861883247019763616694324505901913656388907823283245787567140275246072155203078093858810989448692967345503098957087244458029022329824948486 (-2425058714348140811973/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_47_8 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 2284779075188202020921851838892790345474348539784974196121334998068756036704271481686687212343761628491357485582532380525242894145628199291904607167948124642523752888600369167546987613155178690344038003797596968405332648710927611445187604662100230 (-484038939687965506143/100000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_47_9 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 4080044155013776566166058517522990244918863793959015265700897395876374547104826603831359513140385857281557633877254315188840510141373003924092888873684850633319419518621014853453269117758131499237300884024457730835821872849531280865388902682382465 (-147570493990522779/31250000000000000:ℚ) true)
private def leaf_adv350B2Span11_47_10 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3703357236270803267266080184969507250016962759924460511561347808223575008192207263244684450245543639624412109981898316191211824165421761959143739835938990785780859669852837813594450290602910226626725605627229031982214165686539724566141601977548931 (-570689760969239515353/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_47_11 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 1801908819236991036986566250294102628637417540823722105535692423598867544191780821816193595864618646406540686523357517516699496929160822349875135919605105843280680491012432401210515829600698893838609315957210374982971398227553331981263698462114054 (-151159745221635354051/31250000000000000000:ℚ) true)

private def tree_adv350B2Span11_47 : ChartTree 48 8 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.leaf leaf_adv350B2Span11_47_0)
            (.leaf leaf_adv350B2Span11_47_1))
          (.leaf leaf_adv350B2Span11_47_2))
        (.split 2 false
          (.leaf leaf_adv350B2Span11_47_3)
          (.leaf leaf_adv350B2Span11_47_4)))
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350B2Span11_47_5)
          (.leaf leaf_adv350B2Span11_47_6))
        (.split 2 false
          (.leaf leaf_adv350B2Span11_47_7)
          (.leaf leaf_adv350B2Span11_47_8))))
    (.split 0 false
      (.leaf leaf_adv350B2Span11_47_9)
      (.split 0 true
        (.leaf leaf_adv350B2Span11_47_10)
        (.leaf leaf_adv350B2Span11_47_11)))

private theorem support_adv350B2Span11_47 : ∀ j, ((model_adv350B2Span11_47.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_47_0_valid : leaf_adv350B2Span11_47_0.Valid model_adv350B2Span11_47 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_47) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_adv350B2Span11_47_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_47_1_valid : leaf_adv350B2Span11_47_1.Valid model_adv350B2Span11_47 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_47) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B2Span11_47_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_47_2_valid : leaf_adv350B2Span11_47_2.Valid model_adv350B2Span11_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv350B2Span11_47_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_47_3_valid : leaf_adv350B2Span11_47_3.Valid model_adv350B2Span11_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_adv350B2Span11_47_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_47_4_valid : leaf_adv350B2Span11_47_4.Valid model_adv350B2Span11_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_adv350B2Span11_47_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_47_5_valid : leaf_adv350B2Span11_47_5.Valid model_adv350B2Span11_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_adv350B2Span11_47_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_47_6_valid : leaf_adv350B2Span11_47_6.Valid model_adv350B2Span11_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_adv350B2Span11_47_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_47_7_valid : leaf_adv350B2Span11_47_7.Valid model_adv350B2Span11_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv350B2Span11_47_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_47_8_valid : leaf_adv350B2Span11_47_8.Valid model_adv350B2Span11_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv350B2Span11_47_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_47_9_valid : leaf_adv350B2Span11_47_9.Valid model_adv350B2Span11_47 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_47) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) leaf_adv350B2Span11_47_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_47_10_valid : leaf_adv350B2Span11_47_10.Valid model_adv350B2Span11_47 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_47) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv350B2Span11_47_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_47_11_valid : leaf_adv350B2Span11_47_11.Valid model_adv350B2Span11_47 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_47) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_adv350B2Span11_47_11 (by decide +kernel)

private theorem valid_adv350B2Span11_47 : tree_adv350B2Span11_47.Valid model_adv350B2Span11_47 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B2Span11_47_0_valid,leaf_adv350B2Span11_47_1_valid⟩,leaf_adv350B2Span11_47_2_valid⟩,⟨leaf_adv350B2Span11_47_3_valid,leaf_adv350B2Span11_47_4_valid⟩⟩,⟨⟨leaf_adv350B2Span11_47_5_valid,leaf_adv350B2Span11_47_6_valid⟩,⟨leaf_adv350B2Span11_47_7_valid,leaf_adv350B2Span11_47_8_valid⟩⟩⟩,⟨leaf_adv350B2Span11_47_9_valid,⟨leaf_adv350B2Span11_47_10_valid,leaf_adv350B2Span11_47_11_valid⟩⟩⟩

theorem middlePrimal_replay_adv350B2Span11_47 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_47.orders model_adv350B2Span11_47.signs := by
    simpa only [model_adv350B2Span11_47,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_47.orders model_adv350B2Span11_47.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_47.orders model_adv350B2Span11_47.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_47.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_46_6_valid
    · exact cap_adv350B2Span11_46_0_valid
    · exact cap_adv350B2Span11_47_2_valid
    · exact cap_adv350B2Span11_46_9_valid
    · exact cap_adv350B2Span11_46_7_valid
    · exact cap_adv350B2Span11_46_10_valid
    · exact cap_adv350B2Span11_47_6_valid
    · exact cap_adv350B2Span11_46_11_valid
  have hExtra : model_adv350B2Span11_47.extra.eval (chartPoint p X)≤model_adv350B2Span11_47.extra.bound := by
    simp only [model_adv350B2Span11_47,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_47.signs i (model_adv350B2Span11_47.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_47 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_47,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_47 valid_adv350B2Span11_47
private def cap_adv350B2Span11_48_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_48_1_valid : cap_adv350B2Span11_48_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_48_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_48 : ChartReplay 64 66 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 19389107649867996884410418612832558848941028573524464212996310064727132731432823157753326838600617583621545697596913792179285618973664791427613857162682843851335038053169292712636177620827537652520291241636091813585382787644383949438575560497290303229279797332680380868430458534934996801072132996059831880971008195595159307632415668256927780422860704679678602333431482266630979909657034471984892185246968458278788546472649232223803386157295215871247326351309248649173706726191088101941538482276013815227780141796945138112119167545105953331589432710251472874132664135891504518914147954574758130080512375574096587030529828442342886058530375279108937014159031874201934817144345544374675675535103427030552742469309671790053203200062163311098978656382855688471152296796682575851885224774575361663408994785898960076203917344410024268721343665578926707470621300436518473161879314179194363897203300950073825089540877812852067026852155316662269370347396087459977902921513557290556436558991134741679045229555665334883074794226637118801688163435472983626398710315027222241679160735011878316053926531978884999058060612754245963735118817333107196856188258401696585363685283989295554180285926063150466997690467608850754267997290608690782804466582032645594122840729521664396916865302812754038396961139167218364702323303810579710720873550325236724226656092698140888063923400461021397742895850751160698575913853573534018499706542079983637333680080198247294650315146742233902555318153958526743570531317791264061022180512206564073594541087948452350910253912241664213335548203742956261311230383162384018506465201704762846785564370529197077385409360870132073454221824806881607272115916856554131674527683904484520225198733117676677 j.val
  caps := ![cap_adv350B2Span11_46_6,cap_adv350B2Span11_48_1,cap_adv350B2Span11_46_4,cap_adv350B2Span11_47_2,cap_adv350B2Span11_46_0,cap_adv350B2Span11_46_9,cap_adv350B2Span11_46_7,cap_adv350B2Span11_46_10,cap_adv350B2Span11_47_6,cap_adv350B2Span11_46_11]
  extra := asRow 0 0

private def leaf_adv350B2Span11_48_0 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 4223049309797632284762722049844806807073742820123510880836494424392883870217256848223792745103613197559232139195499155014758528833035825732392915651338498055694364130423728606821514493528847041934721032394326077941905028245008416828641008504668416 (-24319848010345323/5000000000000000:ℚ) true)
private def leaf_adv350B2Span11_48_1 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 4171458048628636802091950029531939660988321072736938325217830541985535773289429737075308745435547708283320592341077651397085438722196590590994807585878613755514996340956651040544405264425668322988003109712742718689643123768305104183989473686454528 (-600568555496793/125000000000000:ℚ) true)
private def leaf_adv350B2Span11_48_2 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 4012669807869880237950411927609077492758174774231867221801923035066531930222603237141450931348649761213207070976616072367472789034211301949418766854409315402875363675614344624908686517831816442186026657104382306477823278639968866300095689016606976 (-288853838079968709/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_48_3 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 4111411276313984964004639901299779581969717470132102346300019711115814573379909785613580009610159541163080263327310700059757159767281265707160856036147972951415682397689532976877458144411837758281176367299058541420941350496665439319930396426391682 (-1183847129923857159/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_48_4 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3772344070795544934185124320182203307974717551065755374933716283863890402190332694354875426484280305605508485361690811644177667176716674808268580979858979862652985931664053293073035784368282888668195760825808390096961045816558167422758797997260929 (-597039299601055978371/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_48_5 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 4211856891290455756431264808580207475479129038184061009657820596085769457257612861105450025262860187521581797736331780182872586680943766404602926954798099743181345292408885931104799107983152224845696294301413881670628475708345207279423266257502464 (-303192410016462515007/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_48_6 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3988441889991187370316526888779175678990568245213702427314726785896160145857754039963254957802311006153832462832305250530144415759916623558481809817192482518453084822868432629041102082942774709239122733213420777699651777381079446757660128806367361 (-299143038386447017263/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_48_7 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 4198484396720765525075010899408719495450110473298412913616998255733063080073414349284196770373549252945660760311742900295289420779513275543813071190257860072563977938514950221936536516740352543557906256412965425583419016396150012040477477667373184 (-604459567818162541719/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_48_8 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3629540883917597052217439564605082462846014162534642851468639659447876405865042258754249183312041442069851436925967376905544898876005659715550965733650388598072214738267998606369492548506007767648995224188664427663309949261133902441244247547838728 (-1216374613487784177837/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_48_9 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3812223094847843130639010888807218357438448922543396291342724306515793882469319594109542117011963468931049911606262464029203394630191207508655146315906486115209377564179592557946528023287455344730519968189157738074324587185213274098341639979139333 (-2396783193327997743147/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_48_10 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 2819449410557269815128459586410103701618998579000337775614383210514992495928026573983379668122461013932329892135127668241119050054015698741913006785743156659645672279562721492606258956902878189286884193844092215629253297508527557654858688713502984 (-2430596749621100578221/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_48_11 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3659982453558204224774088317987533711611673603872708907748819169689415091859417457665205514212976676050533290465013239334146714471323078970275259784666216419124966252910250114512851326956253834581551013535455382008742893007189427188561927458484484 (-607924205350847474811/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_48_12 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 2467969696172024713100816736227483381259149887501943530902164508394000005190138332007678338246439413166667555431023349202878283722892985339487372227078906500126301689772618282035420759475020700472701188468971455768357888486255993908135147292811392 (-2392324583597515782213/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_48_13 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 2223613691358572215989667047221904313469169493645467633595970303894257250006522173077388097716269513134363856963483300108512214877937017902303776707307159185497558195254478076742302562052849051625734423391230135586198263737294731363217782897971332 (-120787445435621618637/25000000000000000000:ℚ) true)

private def tree_adv350B2Span11_48 : ChartTree 66 10 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 1 true
              (.split 2 true
                (.leaf leaf_adv350B2Span11_48_0)
                (.leaf leaf_adv350B2Span11_48_1))
              (.leaf leaf_adv350B2Span11_48_2))
            (.leaf leaf_adv350B2Span11_48_3))
          (.leaf leaf_adv350B2Span11_48_4))
        (.split 0 true
          (.leaf leaf_adv350B2Span11_48_5)
          (.leaf leaf_adv350B2Span11_48_6)))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv350B2Span11_48_7)
          (.leaf leaf_adv350B2Span11_48_8))
        (.split 0 true
          (.leaf leaf_adv350B2Span11_48_9)
          (.leaf leaf_adv350B2Span11_48_10))))
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv350B2Span11_48_11)
        (.leaf leaf_adv350B2Span11_48_12))
      (.leaf leaf_adv350B2Span11_48_13))

private theorem support_adv350B2Span11_48 : ∀ j, ((model_adv350B2Span11_48.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_48_0_valid : leaf_adv350B2Span11_48_0.Valid model_adv350B2Span11_48 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_48) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_adv350B2Span11_48_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_48_1_valid : leaf_adv350B2Span11_48_1.Valid model_adv350B2Span11_48 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_48) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv350B2Span11_48_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_48_2_valid : leaf_adv350B2Span11_48_2.Valid model_adv350B2Span11_48 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_48) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B2Span11_48_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_48_3_valid : leaf_adv350B2Span11_48_3.Valid model_adv350B2Span11_48 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_48) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B2Span11_48_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_48_4_valid : leaf_adv350B2Span11_48_4.Valid model_adv350B2Span11_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv350B2Span11_48_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_48_5_valid : leaf_adv350B2Span11_48_5.Valid model_adv350B2Span11_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false) leaf_adv350B2Span11_48_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_48_6_valid : leaf_adv350B2Span11_48_6.Valid model_adv350B2Span11_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_adv350B2Span11_48_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_48_7_valid : leaf_adv350B2Span11_48_7.Valid model_adv350B2Span11_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv350B2Span11_48_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_48_8_valid : leaf_adv350B2Span11_48_8.Valid model_adv350B2Span11_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv350B2Span11_48_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_48_9_valid : leaf_adv350B2Span11_48_9.Valid model_adv350B2Span11_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv350B2Span11_48_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_48_10_valid : leaf_adv350B2Span11_48_10.Valid model_adv350B2Span11_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_adv350B2Span11_48_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_48_11_valid : leaf_adv350B2Span11_48_11.Valid model_adv350B2Span11_48 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_48) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_adv350B2Span11_48_11 (by decide +kernel)
private theorem leaf_adv350B2Span11_48_12_valid : leaf_adv350B2Span11_48_12.Valid model_adv350B2Span11_48 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_48) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_adv350B2Span11_48_12 (by decide +kernel)
private theorem leaf_adv350B2Span11_48_13_valid : leaf_adv350B2Span11_48_13.Valid model_adv350B2Span11_48 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_48) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true) leaf_adv350B2Span11_48_13 (by decide +kernel)

private theorem valid_adv350B2Span11_48 : tree_adv350B2Span11_48.Valid model_adv350B2Span11_48 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_48_0_valid,leaf_adv350B2Span11_48_1_valid⟩,leaf_adv350B2Span11_48_2_valid⟩,leaf_adv350B2Span11_48_3_valid⟩,leaf_adv350B2Span11_48_4_valid⟩,⟨leaf_adv350B2Span11_48_5_valid,leaf_adv350B2Span11_48_6_valid⟩⟩,⟨⟨leaf_adv350B2Span11_48_7_valid,leaf_adv350B2Span11_48_8_valid⟩,⟨leaf_adv350B2Span11_48_9_valid,leaf_adv350B2Span11_48_10_valid⟩⟩⟩,⟨⟨leaf_adv350B2Span11_48_11_valid,leaf_adv350B2Span11_48_12_valid⟩,leaf_adv350B2Span11_48_13_valid⟩⟩

theorem middlePrimal_replay_adv350B2Span11_48 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_48.orders model_adv350B2Span11_48.signs := by
    simpa only [model_adv350B2Span11_48,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_48.orders model_adv350B2Span11_48.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_48.orders model_adv350B2Span11_48.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_48.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_46_6_valid
    · exact cap_adv350B2Span11_48_1_valid
    · exact cap_adv350B2Span11_46_4_valid
    · exact cap_adv350B2Span11_47_2_valid
    · exact cap_adv350B2Span11_46_0_valid
    · exact cap_adv350B2Span11_46_9_valid
    · exact cap_adv350B2Span11_46_7_valid
    · exact cap_adv350B2Span11_46_10_valid
    · exact cap_adv350B2Span11_47_6_valid
    · exact cap_adv350B2Span11_46_11_valid
  have hExtra : model_adv350B2Span11_48.extra.eval (chartPoint p X)≤model_adv350B2Span11_48.extra.bound := by
    simp only [model_adv350B2Span11_48,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_48.signs i (model_adv350B2Span11_48.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_48 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_48,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_48 valid_adv350B2Span11_48
private def model_adv350B2Span11_49 : ChartReplay 64 23 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 6460872770981806987127824098786728986248667900246674822051688997333014144107392370044523643826916834449129511194473677840330111114178624488408398951462941253769047986549544246261408843836416988633669103388708811870171135048875934571708543911675052318031186096819830495664771347410753446005658180923920214725841183293034897797334007779666693921328179789880861956207040503782660414267647913565176756552167710037299355565135980393323305145937299968713502615664112803481807328064991869865253988466355062629075793461985255344724044343826656642410287429315299707725440690592530667071331056873803251836 j.val
  caps := ![cap_adv350B2Span11_46_0,cap_adv350B2Span11_46_6,cap_adv350B2Span11_46_8,cap_adv350B2Span11_47_2,cap_adv350B2Span11_46_7]
  extra := asRow 0 0

private def leaf_adv350B2Span11_49_0 : ReplayLeaf 23 5 := (decodeReplayLeaf 16 4192081149345347700865648998841920108484412122030258681163482970182309507733111928522996610324535152558129362011503470646475507266758283040295554586128735356733680762684843968605777595264540115038381830535000971616229867986280816046313203230966016 (-1207075367151741963/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_49_1 : ReplayLeaf 23 5 := (decodeReplayLeaf 16 3989536668563954956632906986246722868244374306510909838472419142210420293776342948364327283700756808272058022807550021861130546446325156994602146331119515336311528069106062405491218899606922658234044752375926398989131029858828649511102864844259584 (-1148754348994816767/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_49_2 : ReplayLeaf 23 5 := (decodeReplayLeaf 16 4098030186256940371757224512814486105406034891166173582498347186947258540651933125472839403653775697921660362099714920148669434440798193104516288435752646658280645648714511771361575791564909470962366913389593226883249386659820604584100500531446020 (-1179994172401901901/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_49_3 : ReplayLeaf 23 5 := (decodeReplayLeaf 16 4158015565954333083052408669208118112679915142010149681554523296082253745852349297953505870782144295438900671797723700301524610129683209191572292064371434273589244534664676958923019161091679825562371994877543856342511208982689748739716298655531524 (-299316621012451551/62500000000000000:ℚ) true)

private def tree_adv350B2Span11_49 : ChartTree 23 5 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.leaf leaf_adv350B2Span11_49_0)
        (.leaf leaf_adv350B2Span11_49_1))
      (.leaf leaf_adv350B2Span11_49_2))
    (.leaf leaf_adv350B2Span11_49_3)

private theorem support_adv350B2Span11_49 : ∀ j, ((model_adv350B2Span11_49.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_49_0_valid : leaf_adv350B2Span11_49_0.Valid model_adv350B2Span11_49 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_49) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_adv350B2Span11_49_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_49_1_valid : leaf_adv350B2Span11_49_1.Valid model_adv350B2Span11_49 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_49) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv350B2Span11_49_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_49_2_valid : leaf_adv350B2Span11_49_2.Valid model_adv350B2Span11_49 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_49) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_adv350B2Span11_49_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_49_3_valid : leaf_adv350B2Span11_49_3.Valid model_adv350B2Span11_49 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_49) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B2Span11_49_3 (by decide +kernel)

private theorem valid_adv350B2Span11_49 : tree_adv350B2Span11_49.Valid model_adv350B2Span11_49 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B2Span11_49_0_valid,leaf_adv350B2Span11_49_1_valid⟩,leaf_adv350B2Span11_49_2_valid⟩,leaf_adv350B2Span11_49_3_valid⟩

theorem middlePrimal_replay_adv350B2Span11_49 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_49.orders model_adv350B2Span11_49.signs := by
    simpa only [model_adv350B2Span11_49,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_49.orders model_adv350B2Span11_49.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_49.orders model_adv350B2Span11_49.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_49.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_46_0_valid
    · exact cap_adv350B2Span11_46_6_valid
    · exact cap_adv350B2Span11_46_8_valid
    · exact cap_adv350B2Span11_47_2_valid
    · exact cap_adv350B2Span11_46_7_valid
  have hExtra : model_adv350B2Span11_49.extra.eval (chartPoint p X)≤model_adv350B2Span11_49.extra.bound := by
    simp only [model_adv350B2Span11_49,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_49.signs i (model_adv350B2Span11_49.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_49 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_49,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_49 valid_adv350B2Span11_49
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(73/20 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![false,false,true],![true,true,true]],![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,true,true]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_46 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_47 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_48 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_49 p ha hb X h

#print axioms solution
