-- Prove2me | solution 1 for Hlawka350.advB2Span11p20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:38:22.565263+00:00
-- url     : https://prove2.me/submissions/f13dbec2-ffdb-4f60-af61-51af43be747f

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
private def cap_adv350B2Span11_63_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_63_0_valid : cap_adv350B2Span11_63_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_63_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_63_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(376919/50000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_63_1_valid : cap_adv350B2Span11_63_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_63_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_63_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2453781729917/2500000000000:ℚ),(8148761/100000000:ℚ),(750169/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_63_2_valid : cap_adv350B2Span11_63_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_63_2) (p:=(18/5:ℚ)) (caps:=![⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_63_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_63_3_valid : cap_adv350B2Span11_63_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_63_3) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_63_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2453781729917/2500000000000:ℚ),(750169/100000000:ℚ),(8148761/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_63_4_valid : cap_adv350B2Span11_63_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_63_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_63_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(981512693377/1000000000000:ℚ),(4430399/100000000:ℚ),(8148761/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_63_5_valid : cap_adv350B2Span11_63_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_63_5) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_63_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(376919/50000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_63_6_valid : cap_adv350B2Span11_63_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_63_6) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_63_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(981512693377/1000000000000:ℚ),(8148761/100000000:ℚ),(4430399/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_63_7_valid : cap_adv350B2Span11_63_7.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_63_7) (p:=(18/5:ℚ)) (caps:=![⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_63_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_63_8_valid : cap_adv350B2Span11_63_8.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_63_8) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_63_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_63_9_valid : cap_adv350B2Span11_63_9.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_63_9) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_63_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21232607/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_63_10_valid : cap_adv350B2Span11_63_10.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_63_10) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_63_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_63_11_valid : cap_adv350B2Span11_63_11.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_63_11) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_63_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_63_12_valid : cap_adv350B2Span11_63_12.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_63_12) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_63_13 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_63_13_valid : cap_adv350B2Span11_63_13.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_63_13) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_63_14 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(19006957/50000000:ℚ),(10187681/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_63_14_valid : cap_adv350B2Span11_63_14.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_63_14) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_63 : ChartReplay 64 49 15 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 170250448818347751183652237800077350225840310437599603918769688889855855691904628614444501868520951710455859285266328959091165300521804227601027292989780979488057961892248637373019347275126906435486540543042541056202288788391479506700176969243237357317517049467185543963575766371587001682851549437679981585670344026956720052210913381392606687205891681521274368334865039069131191887048669924283932787771274257854388899862572321877079562483104894078593815168642638312333718670257737480803402014951857446974454371762287414858522947391273379601400269473136193624197250066733805324153745961762017628826093817144720961452777812711097118238088831186854162919235751652673545283642828670190989441560931219462267532169796187027280922335877463987196829440252988886140254183535945051063514192724872735885112323027682139701659875276196909668995445795453946414431944816653771435166312014222428754230629269529901184100918091771869794334474455818479411572387706094505957886016205495492700143396232225643756139777304379144140182496783966042087714260106638976564976249192315410258421659258240611327451713720218020165466940970117822718157269846874772905259641149451931308561875322618608996355921194500155693016386660742544734381926299966484480412185042976911082172259318853050729765062331 j.val
  caps := ![cap_adv350B2Span11_63_0,cap_adv350B2Span11_63_1,cap_adv350B2Span11_63_2,cap_adv350B2Span11_63_3,cap_adv350B2Span11_63_4,cap_adv350B2Span11_63_5,cap_adv350B2Span11_63_6,cap_adv350B2Span11_63_7,cap_adv350B2Span11_63_8,cap_adv350B2Span11_63_9,cap_adv350B2Span11_63_10,cap_adv350B2Span11_63_11,cap_adv350B2Span11_63_12,cap_adv350B2Span11_63_13,cap_adv350B2Span11_63_14]
  extra := asRow 0 0

private def leaf_adv350B2Span11_63_0 : ReplayLeaf 49 15 := (decodeReplayLeaf 16 4222575437975064832394214783388970568277001374210528800828694888163307067562875930019631302366997825824164217386505441962777132190126463988125016441408598306782781361394695654059275623636644771297114134947040653572687166470450549515954008131010690 (-12158559427674657/2500000000000000:ℚ) true)
private def leaf_adv350B2Span11_63_1 : ReplayLeaf 49 15 := (decodeReplayLeaf 16 4200520667675138308098529407418247937377460767987171824159177220559985552634004985165168739354521587629294592958356763107736195648947966448000119807254092772763598163950440984485442889668438138405768421927340362542672093728523349539516467177123970 (-604752740482517871/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_63_2 : ReplayLeaf 49 15 := (decodeReplayLeaf 16 4170274684442251521909431029875154045503030468376457277695013050824160489320243011800185692184028103055730441728741362172982577459405269537235740510742792534981621925478092149067794568044280326030857882570521838313126265998631162878871400486858882 (-1200796361412996321/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_63_3 : ReplayLeaf 49 15 := (decodeReplayLeaf 16 4075143555109580632437858722177625140668854078574128649071129779685216505094623130224678934930566534586396466309492793031778055225762335133397138703351535123436292024823194317965432096950951783232435814804034330215381627362584527938359667987906690 (-117340414715578203/25000000000000000:ℚ) true)
private def leaf_adv350B2Span11_63_4 : ReplayLeaf 49 15 := (decodeReplayLeaf 16 4189143758753006836806920787743583360064236189827712277246513716981518198378643219924198090593378420068469912034232351230552273984102601897266653486219099380524192705317120414209958685092085097675274271702438784132778467855239580061015797270003842 (-1206229564968387/250000000000000:ℚ) true)
private def leaf_adv350B2Span11_63_5 : ReplayLeaf 49 15 := (decodeReplayLeaf 16 4075809340722544974657755727123394321778100116156512613771507437167210326658017691806141902972115358157112059484275819575109818668269993646362479384910749583363763731760968750766247422488274309460285223797433288828835958467637219381866615830433920 (-586797930323904909/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_63_6 : ReplayLeaf 49 15 := (decodeReplayLeaf 16 3939165185191411667926701258989847633975489335247622300962933240456013015707491258088449324447724158512884875939473168478328401085505641478039613041376986415933017190853996413516972994833490338782413405887880501413384249898916797119443539262476418 (-283562571899709801/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_63_7 : ReplayLeaf 49 15 := (decodeReplayLeaf 16 4131048136020982140332299914963517764132559935276025654445256064126390818157816312301294760051878119547460235441338445622621093367124115967394542725811860039567514088558710533768926163037513924932275827138269587153702826895862679607944655989653632 (-1189501406792847867/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_63_8 : ReplayLeaf 49 15 := (decodeReplayLeaf 16 4093877159330237384029131693834125968919876979608275483493937304387433055528907608339593557441002019709950797708665491201800187017569797958018179865123285404480960531800622921604014433564707700821675340411687828425123093951638572143620698824368258 (-589399163979535317/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_63_9 : ReplayLeaf 49 15 := (decodeReplayLeaf 16 4019162526454583368719369759268974654849147147927549426732921769065450928000891320935476880654344992902996395940202700844639134193498038637972020108473557109643298197667878155747689346904426402917370986531108528599971588843593356117623195635601538 (-1157284885604033271/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_63_10 : ReplayLeaf 49 15 := (decodeReplayLeaf 16 4225525070625152525057946657701584571306293724652491695400083284879333576902288993837948605227830719627974015939296460061237282830979903382732649104773659290999290166167296314248906767457263455857138094028152324735545806788257587212185580307247234 (-76044078892468953/15625000000000000:ℚ) true)

private def tree_adv350B2Span11_63 : ChartTree 49 15 :=
  .split 2 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 2 true
                    (.split 1 false
                      (.leaf leaf_adv350B2Span11_63_0)
                      (.leaf leaf_adv350B2Span11_63_1))
                    (.leaf leaf_adv350B2Span11_63_2))
                  (.leaf leaf_adv350B2Span11_63_3))
                (.leaf leaf_adv350B2Span11_63_4))
              (.leaf leaf_adv350B2Span11_63_5))
            (.leaf leaf_adv350B2Span11_63_6))
          (.leaf leaf_adv350B2Span11_63_7))
        (.leaf leaf_adv350B2Span11_63_8))
      (.leaf leaf_adv350B2Span11_63_9))
    (.leaf leaf_adv350B2Span11_63_10)

private theorem support_adv350B2Span11_63 : ∀ j, ((model_adv350B2Span11_63.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_63_0_valid : leaf_adv350B2Span11_63_0.Valid model_adv350B2Span11_63 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_63) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_adv350B2Span11_63_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_63_1_valid : leaf_adv350B2Span11_63_1.Valid model_adv350B2Span11_63 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_63) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B2Span11_63_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_63_2_valid : leaf_adv350B2Span11_63_2.Valid model_adv350B2Span11_63 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_63) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B2Span11_63_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_63_3_valid : leaf_adv350B2Span11_63_3.Valid model_adv350B2Span11_63 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_63) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B2Span11_63_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_63_4_valid : leaf_adv350B2Span11_63_4.Valid model_adv350B2Span11_63 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_63) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B2Span11_63_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_63_5_valid : leaf_adv350B2Span11_63_5.Valid model_adv350B2Span11_63 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_63) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv350B2Span11_63_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_63_6_valid : leaf_adv350B2Span11_63_6.Valid model_adv350B2Span11_63 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_63) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B2Span11_63_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_63_7_valid : leaf_adv350B2Span11_63_7.Valid model_adv350B2Span11_63 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_63) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B2Span11_63_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_63_8_valid : leaf_adv350B2Span11_63_8.Valid model_adv350B2Span11_63 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_63) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B2Span11_63_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_63_9_valid : leaf_adv350B2Span11_63_9.Valid model_adv350B2Span11_63 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_63) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv350B2Span11_63_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_63_10_valid : leaf_adv350B2Span11_63_10.Valid model_adv350B2Span11_63 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_63) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv350B2Span11_63_10 (by decide +kernel)

private theorem valid_adv350B2Span11_63 : tree_adv350B2Span11_63.Valid model_adv350B2Span11_63 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_63_0_valid,leaf_adv350B2Span11_63_1_valid⟩,leaf_adv350B2Span11_63_2_valid⟩,leaf_adv350B2Span11_63_3_valid⟩,leaf_adv350B2Span11_63_4_valid⟩,leaf_adv350B2Span11_63_5_valid⟩,leaf_adv350B2Span11_63_6_valid⟩,leaf_adv350B2Span11_63_7_valid⟩,leaf_adv350B2Span11_63_8_valid⟩,leaf_adv350B2Span11_63_9_valid⟩,leaf_adv350B2Span11_63_10_valid⟩

theorem middlePrimal_replay_adv350B2Span11_63 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_63.orders model_adv350B2Span11_63.signs := by
    simpa only [model_adv350B2Span11_63,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_63.orders model_adv350B2Span11_63.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_63.orders model_adv350B2Span11_63.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_63.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_63_0_valid
    · exact cap_adv350B2Span11_63_1_valid
    · exact cap_adv350B2Span11_63_2_valid
    · exact cap_adv350B2Span11_63_3_valid
    · exact cap_adv350B2Span11_63_4_valid
    · exact cap_adv350B2Span11_63_5_valid
    · exact cap_adv350B2Span11_63_6_valid
    · exact cap_adv350B2Span11_63_7_valid
    · exact cap_adv350B2Span11_63_8_valid
    · exact cap_adv350B2Span11_63_9_valid
    · exact cap_adv350B2Span11_63_10_valid
    · exact cap_adv350B2Span11_63_11_valid
    · exact cap_adv350B2Span11_63_12_valid
    · exact cap_adv350B2Span11_63_13_valid
    · exact cap_adv350B2Span11_63_14_valid
  have hExtra : model_adv350B2Span11_63.extra.eval (chartPoint p X)≤model_adv350B2Span11_63.extra.bound := by
    simp only [model_adv350B2Span11_63,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_63.signs i (model_adv350B2Span11_63.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_63 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_63,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_63 valid_adv350B2Span11_63
private def model_adv350B2Span11_64 : ChartReplay 64 32 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 381715134397485599179640984976720168639314008207742423217796954089891968107783148201732458552937269023115176452917491802897426549839424404303265314196088139572024254843075631576683531411922184539192962049577654927570089346436890130165899506757716284190509801631907378942408143129413439741351678736637805861218659360215134496886852664923633444814004657982405872126948535893469657722805701199183065170550527317477106091084413638412693867267522964742589235039464903818820135395342957175133075001979211394760707843739313677080528902280526861676432518710188811081892541204674374157007460274307216387912619016116801514844265659281471170621093109081456025686834999818448230577817811840814339114094357823358232639433525018074202788313844825098020086932807801689735408790706302667857768825920557231220434118472598385323178021553811652732 j.val
  caps := ![cap_adv350B2Span11_63_0,cap_adv350B2Span11_63_8,cap_adv350B2Span11_63_11,cap_adv350B2Span11_63_9,cap_adv350B2Span11_63_10]
  extra := asRow 0 0

private def leaf_adv350B2Span11_64_0 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 4223242890591636901058467799880089957152847839069564966344836698831195985396763654917283510206751750586584283053422361215599325550865655930643033947381167276895894834902150665780139048026572851460197789766408961638061156381471903577533590656258178 (-76003009889160969/15625000000000000:ℚ) true)
private def leaf_adv350B2Span11_64_1 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 4047773413570187478861477123668642719591668243208173228062613344711555972500476257937310010675346445804260713010245774775235035573552830629783285494081742094620693265585422090239161025230483114523968715804433603680463768041531727875430299776000128 (-582761577521152641/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_64_2 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 4103731156268532973085516105082499249504316503945658011216478250245525806000266663948761067067166114470984513302112123077423869582052447865813760536370974109065731366418997922799168945174347397715404023225636761132165119009175145193971125680873602 (-590817859062290457/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_64_3 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 4119481605438416617776216584936921814868562814399755250048620822764915239394880500268122831872340956479409603381803963222947339127538684815632049338297259242935677100865839839161737558152882800313218445209652781644740525904247074625804677690728578 (-1186170918238516971/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_64_4 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3984717282991796355562194636029234813020262533389126142186024812837880796202520122146142006427166256651857477379830180309735153285195957958743411376366307744910033222165439269264938196743727317107386722079964644097555305596384443376482496269090946 (-229473327569944047/50000000000000000:ℚ) true)
private def leaf_adv350B2Span11_64_5 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3955399768674826115333271790487332967269275245616846061562471562865986173869587281654166926368106801223348523976155767536640771179826899277713494830038561083621936735164907966381704693388565936733656851800664187364595921606804439664321270272069762 (-113892492115167309/25000000000000000:ℚ) true)
private def leaf_adv350B2Span11_64_6 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3929055745997087252543038990993448286906538392566026406707083867452021567215744181799145030185471377922879063509604608841405732473375151806007306063145349490973245928552952003148108936356864897348887742104991223796299223726485236891360440402469124 (-1131339362882747590149/250000000000000000000:ℚ) true)

private def tree_adv350B2Span11_64 : ChartTree 32 5 :=
  .split 2 true
    (.split 1 true
      (.split 0 true
        (.split 2 false
          (.split 0 false
            (.split 1 false
              (.leaf leaf_adv350B2Span11_64_0)
              (.leaf leaf_adv350B2Span11_64_1))
            (.leaf leaf_adv350B2Span11_64_2))
          (.leaf leaf_adv350B2Span11_64_3))
        (.leaf leaf_adv350B2Span11_64_4))
      (.leaf leaf_adv350B2Span11_64_5))
    (.leaf leaf_adv350B2Span11_64_6)

private theorem support_adv350B2Span11_64 : ∀ j, ((model_adv350B2Span11_64.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_64_0_valid : leaf_adv350B2Span11_64_0.Valid model_adv350B2Span11_64 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_64) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false) leaf_adv350B2Span11_64_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_64_1_valid : leaf_adv350B2Span11_64_1.Valid model_adv350B2Span11_64 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_64) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_adv350B2Span11_64_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_64_2_valid : leaf_adv350B2Span11_64_2.Valid model_adv350B2Span11_64 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_64) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B2Span11_64_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_64_3_valid : leaf_adv350B2Span11_64_3.Valid model_adv350B2Span11_64 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_64) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_adv350B2Span11_64_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_64_4_valid : leaf_adv350B2Span11_64_4.Valid model_adv350B2Span11_64 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_64) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv350B2Span11_64_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_64_5_valid : leaf_adv350B2Span11_64_5.Valid model_adv350B2Span11_64 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_64) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350B2Span11_64_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_64_6_valid : leaf_adv350B2Span11_64_6.Valid model_adv350B2Span11_64 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_64) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B2Span11_64_6 (by decide +kernel)

private theorem valid_adv350B2Span11_64 : tree_adv350B2Span11_64.Valid model_adv350B2Span11_64 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_64_0_valid,leaf_adv350B2Span11_64_1_valid⟩,leaf_adv350B2Span11_64_2_valid⟩,leaf_adv350B2Span11_64_3_valid⟩,leaf_adv350B2Span11_64_4_valid⟩,leaf_adv350B2Span11_64_5_valid⟩,leaf_adv350B2Span11_64_6_valid⟩

theorem middlePrimal_replay_adv350B2Span11_64 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_64.orders model_adv350B2Span11_64.signs := by
    simpa only [model_adv350B2Span11_64,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_64.orders model_adv350B2Span11_64.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_64.orders model_adv350B2Span11_64.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_64.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_63_0_valid
    · exact cap_adv350B2Span11_63_8_valid
    · exact cap_adv350B2Span11_63_11_valid
    · exact cap_adv350B2Span11_63_9_valid
    · exact cap_adv350B2Span11_63_10_valid
  have hExtra : model_adv350B2Span11_64.extra.eval (chartPoint p X)≤model_adv350B2Span11_64.extra.bound := by
    simp only [model_adv350B2Span11_64,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_64.signs i (model_adv350B2Span11_64.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_64 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_64,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_64 valid_adv350B2Span11_64
private def cap_adv350B2Span11_65_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6779395183953/10000000000000:ℚ),(913451/2500000:ℚ),(913451/2500000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_65_9_valid : cap_adv350B2Span11_65_9.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_65_9) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_65 : ChartReplay 64 94 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 2064788112948425559436719906433477899520549676252864839685829955239583118580924197681855065779433852822335188302472642860958618685795285981656077775429650861709035627129417395449900832039062106110936476072582659495656772560321103976372180400474845389381941294409876368251349705198473833065969916831473598669517085956432193380325841481739670233304768219661959245495802078964011667006335824467473307485419438811832584165863129970040776727910957224300057496917817523465211062905093957187317442253174333647096467337071169163793236967666372042358804317560793864771974763367581794699859871640149696188513848030705147440937095066191857310944283409295401230675272136607065914449597685550367336778588374070269555653588140766031969998594638822546895406439731032525473359784585922866871664617708118950552842170159047114055675364529655116430126719610625631736807899078626713417582740137707153864477817431839187136563092268160217692044088561192243037359215826760060819953407789215951942860047445258768601373565572746797413387504329331327476640012365190127706787411931975387196257104919593279201769300736886069527829155426986437699545146162846080761574447113650646081445503894837322747680186337489669841477229085560105093134446407506498737998094075612617033097478651709072747785536915031841253656079024076188721590708454144712030134729589523230595343150337448927643180154854403758191128427078815340410911421257401922012714897501259087583769642949693786662898032008197046257444570501891844167818771614118363690056457570966162860249206509551850038135684121924829702553423278676797806368907200046643685716440737962874719512141902407300968333384807488544126356736944541371264683588593196501343414097068458197535080583031503395517082473083755838746416263396001403076172201902203513565729700320546942662486340274510124968421237944533265079722250778258113394444347369693384053225982933859541756060943375778689245391459548709466148785441179776490803255885889430842919945831689911685173240043288273943139378593128281926458441805225026560229018304588137652966895380193858309120197222560274870679309066125085991302718236431694655600239902651143933458102653940235295690138402854767377988259163962957930256498434969273669163698032389986561132112935758528359908706704083155243051153963648972197686849302354637575598549116772386681431323543247354114806985495699038485326470649598511721834301102157506939020597368778545294784610405621163439727119494614378247762254 j.val
  caps := ![cap_adv350B2Span11_63_0,cap_adv350B2Span11_63_3,cap_adv350B2Span11_63_5,cap_adv350B2Span11_63_12,cap_adv350B2Span11_63_8,cap_adv350B2Span11_63_13,cap_adv350B2Span11_63_11,cap_adv350B2Span11_63_9,cap_adv350B2Span11_63_10,cap_adv350B2Span11_65_9,cap_adv350B2Span11_63_14]
  extra := asRow 0 0

private def leaf_adv350B2Span11_65_0 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4224211836438914690361334175366247440895246801222843665882705630512743875906263511139601655699689709757818341469829270632255724069859058720962831349938052285772799944136747234095599761643380427766249218756462002384146789513499663696106199243948288 (-1216327156839257829/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_65_1 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4163514906670126077668266144186193411518220890281839383146484930496673514946448865231310570464790712880818435819604908498513975060358856395825293374383773009244598808790139962532606973469396888751561614643687794993981495405567307716673222328152320 (-239769989460722059041/50000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_65_2 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 3907870265984984229328135066723627084368204042833145334468081471289550542298729287154905254193974285447606839508667660695162100521086669355441914857794429247001452664473061005298103026852113794790876080114283121686867878338233247639548779181244672 (-1125239187334628559/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_65_3 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4099149735461448231444225480734205763482362629013354530395612606798778834555152910269273242605411114012167301595340284520269653361949545618018493549356724307462952744067724167919719546741544317370613109714570394514290044555921331547339779957719296 (-1180316516088072861/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_65_4 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4099816068059971639592025805834813307428265206592025314167519826384400392616358226167863206579101140356013146563509740023493009584902899646413404643598247079612947147458597680623324341875263764479924485429519474445910153879633552261501089521889410 (-59025419397989572659/12500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_65_5 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4146016395841571899753339448147485454569771691602891507741665840367539972498934539337123364231380466652794517542260501091422033637006578750876150872301176098145707348245782607410252057295682333575947940659792443398173166063981097033688667775697157 (-1193811389371922697/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_65_6 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4101290480657579782271490385352590608906545997446253717692424331379389514319511400804129107177679841709158979563028499145479421377362398585581461707857560644662611467817555743143302463783261519858875473024582956868944061610779971816200783342137472 (-295233233365942865127/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_65_7 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 3403100010600096235054630063301843026781323664778302496629150591190050057589188183391409403861301051615689888089889255223187753162951271320693415853576359755749059799550896561426769155326143647644507955333039431512877874873802187548298028880101641 (-1197548826974733153/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_65_8 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4033491412250626391033905300407983214212261579506232338284282513016682547486753861503493039865249586724013111210446201056318075033015621700200779104541317742225899465946004088131480148948106480361944112600466485914582467344158399205077957457694985 (-464564300212249647141/100000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_65_9 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4178201781491033822238060754269062701317221087898150775343080435897677536400845819968544372394762756705150352057853240988156535943513096791359936059524428196299650598950461146506651466575680061309638022419406111265924273587399257312735326839374080 (-1203078911771889423/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_65_10 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4113885318044034164585422647320454381898369092223184302493993571650590905711352266919063668905991561526907321991969012834952499191386165337294558300269335930392569431159357617845669465802822596641509472334319067815529232008345865228421558034915457 (-1184559517267266123/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_65_11 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 3671402704574148611380675143849416121219707332477555307779121626926915736546388154120444947769224596367412049680541039812002912960855512991396697091309621289561806782444454520324945705473028419023724023534965514734888671085927504555969041546477829 (-1208953351746059991/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_65_12 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 3827955128837243266395095732587660721947476949066968065656309799006345187692649926199489687346728105786868074141973849173600169054554909419940262616863498345318772804824737053613298950706242105331389539619509217392330049599518808003547692323516545 (-1216544125489682007/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_65_13 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4204190237508526509889712627504648145503311828649578022087158922067118457924465881110075085989927810415631523177463570363263115001567187618397394582925200269604291572788493535371778560939673987664781954081446753171448080463733987986911122514714755 (-30264052451441904687/6250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_65_14 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 1970341457277241137346290354981778173706982623621871469823368599760340257596627642219096320804085123984460831055548953264906736067349432954360312039091812087809534805697430727459306855802598407546570925618779367467225001775491340113212525491650825 (-1216670795309330225787/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_65_15 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 2008801001710209250158930871150124293959523286757414127410220586588897761355375572708731234220632939639184002309117485739139452419056317013687008040223286347473386830875755326172133233212842901139265366887529296273299814136704458037233085008740481 (-605954939978021604189/125000000000000000000:ℚ) true)

private def tree_adv350B2Span11_65 : ChartTree 94 11 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 1 true
                (.leaf leaf_adv350B2Span11_65_0)
                (.leaf leaf_adv350B2Span11_65_1))
              (.leaf leaf_adv350B2Span11_65_2))
            (.leaf leaf_adv350B2Span11_65_3))
          (.leaf leaf_adv350B2Span11_65_4))
        (.leaf leaf_adv350B2Span11_65_5))
      (.split 0 true
        (.leaf leaf_adv350B2Span11_65_6)
        (.split 2 true
          (.leaf leaf_adv350B2Span11_65_7)
          (.leaf leaf_adv350B2Span11_65_8))))
    (.split 0 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.leaf leaf_adv350B2Span11_65_9)
            (.leaf leaf_adv350B2Span11_65_10))
          (.leaf leaf_adv350B2Span11_65_11))
        (.leaf leaf_adv350B2Span11_65_12))
      (.split 0 true
        (.leaf leaf_adv350B2Span11_65_13)
        (.split 2 true
          (.leaf leaf_adv350B2Span11_65_14)
          (.leaf leaf_adv350B2Span11_65_15))))

private theorem support_adv350B2Span11_65 : ∀ j, ((model_adv350B2Span11_65.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_65_0_valid : leaf_adv350B2Span11_65_0.Valid model_adv350B2Span11_65 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_65) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false) leaf_adv350B2Span11_65_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_65_1_valid : leaf_adv350B2Span11_65_1.Valid model_adv350B2Span11_65 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_65) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B2Span11_65_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_65_2_valid : leaf_adv350B2Span11_65_2.Valid model_adv350B2Span11_65 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_65) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_adv350B2Span11_65_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_65_3_valid : leaf_adv350B2Span11_65_3.Valid model_adv350B2Span11_65 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_65) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350B2Span11_65_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_65_4_valid : leaf_adv350B2Span11_65_4.Valid model_adv350B2Span11_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B2Span11_65_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_65_5_valid : leaf_adv350B2Span11_65_5.Valid model_adv350B2Span11_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv350B2Span11_65_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_65_6_valid : leaf_adv350B2Span11_65_6.Valid model_adv350B2Span11_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_adv350B2Span11_65_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_65_7_valid : leaf_adv350B2Span11_65_7.Valid model_adv350B2Span11_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_adv350B2Span11_65_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_65_8_valid : leaf_adv350B2Span11_65_8.Valid model_adv350B2Span11_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv350B2Span11_65_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_65_9_valid : leaf_adv350B2Span11_65_9.Valid model_adv350B2Span11_65 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_65) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) leaf_adv350B2Span11_65_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_65_10_valid : leaf_adv350B2Span11_65_10.Valid model_adv350B2Span11_65 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_65) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv350B2Span11_65_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_65_11_valid : leaf_adv350B2Span11_65_11.Valid model_adv350B2Span11_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B2Span11_65_11 (by decide +kernel)
private theorem leaf_adv350B2Span11_65_12_valid : leaf_adv350B2Span11_65_12.Valid model_adv350B2Span11_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true) leaf_adv350B2Span11_65_12 (by decide +kernel)
private theorem leaf_adv350B2Span11_65_13_valid : leaf_adv350B2Span11_65_13.Valid model_adv350B2Span11_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_adv350B2Span11_65_13 (by decide +kernel)
private theorem leaf_adv350B2Span11_65_14_valid : leaf_adv350B2Span11_65_14.Valid model_adv350B2Span11_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_adv350B2Span11_65_14 (by decide +kernel)
private theorem leaf_adv350B2Span11_65_15_valid : leaf_adv350B2Span11_65_15.Valid model_adv350B2Span11_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv350B2Span11_65_15 (by decide +kernel)

private theorem valid_adv350B2Span11_65 : tree_adv350B2Span11_65.Valid model_adv350B2Span11_65 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_65_0_valid,leaf_adv350B2Span11_65_1_valid⟩,leaf_adv350B2Span11_65_2_valid⟩,leaf_adv350B2Span11_65_3_valid⟩,leaf_adv350B2Span11_65_4_valid⟩,leaf_adv350B2Span11_65_5_valid⟩,⟨leaf_adv350B2Span11_65_6_valid,⟨leaf_adv350B2Span11_65_7_valid,leaf_adv350B2Span11_65_8_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv350B2Span11_65_9_valid,leaf_adv350B2Span11_65_10_valid⟩,leaf_adv350B2Span11_65_11_valid⟩,leaf_adv350B2Span11_65_12_valid⟩,⟨leaf_adv350B2Span11_65_13_valid,⟨leaf_adv350B2Span11_65_14_valid,leaf_adv350B2Span11_65_15_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B2Span11_65 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_65.orders model_adv350B2Span11_65.signs := by
    simpa only [model_adv350B2Span11_65,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_65.orders model_adv350B2Span11_65.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_65.orders model_adv350B2Span11_65.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_65.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_63_0_valid
    · exact cap_adv350B2Span11_63_3_valid
    · exact cap_adv350B2Span11_63_5_valid
    · exact cap_adv350B2Span11_63_12_valid
    · exact cap_adv350B2Span11_63_8_valid
    · exact cap_adv350B2Span11_63_13_valid
    · exact cap_adv350B2Span11_63_11_valid
    · exact cap_adv350B2Span11_63_9_valid
    · exact cap_adv350B2Span11_63_10_valid
    · exact cap_adv350B2Span11_65_9_valid
    · exact cap_adv350B2Span11_63_14_valid
  have hExtra : model_adv350B2Span11_65.extra.eval (chartPoint p X)≤model_adv350B2Span11_65.extra.bound := by
    simp only [model_adv350B2Span11_65,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_65.signs i (model_adv350B2Span11_65.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_65 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_65,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_65 valid_adv350B2Span11_65
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(73/20 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![true,false,true],![true,true,true]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_63 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_64 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_65 p ha hb X h

#print axioms solution
