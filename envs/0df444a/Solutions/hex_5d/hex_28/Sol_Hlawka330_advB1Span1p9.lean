-- Prove2me | solution 1 for Hlawka330.advB1Span1p9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:19:18.162231+00:00
-- url     : https://prove2.me/submissions/62d30dac-0932-4a16-a81f-2eff68c82676

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B1Span1N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222767677772, 10222767677775), (10446983114162, 10446983114165), (10672633567948, 10672633567951),
  (10899706599161, 10899706599164), (11128190057612, 11128190057615), (11358072072033, 11358072072036), (11589341039764, 11589341039767),
  (11821985616969, 11821985616972), (12055994709334, 12055994709337), (12291357463227, 12291357463230), (12528063257285, 12528063257288),
  (12766101694402, 12766101694405), (13005462594100, 13005462594103), (13246135985249, 13246135985252), (13488112099129, 13488112099132),
  (13731381362802, 13731381362805), (13975934392784, 13975934392787), (14221761988995, 14221761988998), (14468855128978, 14468855128981),
  (14717204962364, 14717204962367), (14966802805575, 14966802805578), (15217640136749, 15217640136752), (15469708590881, 15469708590884),
  (15722999955157, 15722999955160), (15977506164489, 15977506164492), (16233219297218, 16233219297221), (16490131570998, 16490131571001),
  (16748235338835, 16748235338838), (17007523085287, 17007523085290), (17267987422805, 17267987422808), (17529621088217, 17529621088220),
  (17792416939346, 17792416939349), (18056367951745, 18056367951748), (18321467215570, 18321467215573), (18587707932549, 18587707932552),
  (18855083413074, 18855083413077), (19123587073388, 19123587073391), (19393212432883, 19393212432886), (19663953111480, 19663953111483),
  (19935802827110, 19935802827113), (20208755393277, 20208755393280), (20482804716708, 20482804716711), (20757944795076, 20757944795079),
  (21034169714808, 21034169714811), (21311473648960, 21311473648963), (21589850855161, 21589850855164), (21869295673630, 21869295673633),
  (22149802525249, 22149802525252), (22431365909706, 22431365909709), (22713980403692, 22713980403695), (22997640659153, 22997640659156),
  (23282341401604, 23282341401607), (23568077428485, 23568077428488), (23854843607577, 23854843607580), (24142634875459, 24142634875462),
  (24431446236017, 24431446236020), (24721272758990, 24721272758993), (25012109578571, 25012109578574), (25303951892036, 25303951892039),
  (25596794958422, 25596794958425), (25890634097239, 25890634097242), (26185464687222, 26185464687225), (26481282165114, 26481282165117),
  (26778082024488, 26778082024491)
]

def supportGridAdverse375BLower330B1Span1N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B1Span1N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B1Span1N64 : supportGridAdverse375BLower330B1Span1N64.Valid (27/19:ℚ) (27/19:ℚ) := by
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
private def cap_adv330B1Span1p9_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p9_0_0_valid : cap_adv330B1Span1p9_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p9_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p9_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p9_0_1_valid : cap_adv330B1Span1p9_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p9_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p9_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(568489/50000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p9_0_2_valid : cap_adv330B1Span1p9_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p9_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p9_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p9_0_3_valid : cap_adv330B1Span1p9_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p9_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p9_0_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(5091907/50000000:ℚ),(568489/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p9_0_4_valid : cap_adv330B1Span1p9_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p9_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p9_0_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(5091907/50000000:ℚ),(1125603/20000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p9_0_5_valid : cap_adv330B1Span1p9_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p9_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p9_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(354013/6250000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p9_0_6_valid : cap_adv330B1Span1p9_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p9_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p9_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(1125603/20000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p9_0_7_valid : cap_adv330B1Span1p9_0_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p9_0_7) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p9_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p9_0_8_valid : cap_adv330B1Span1p9_0_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p9_0_8) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p9_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p9_0_9_valid : cap_adv330B1Span1p9_0_9.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p9_0_9) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p9_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p9_0_10_valid : cap_adv330B1Span1p9_0_10.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p9_0_10) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p9_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_adv330B1Span1p9_0_11_valid : cap_adv330B1Span1p9_0_11.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p9_0_11) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p9_0_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p9_0_12_valid : cap_adv330B1Span1p9_0_12.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p9_0_12) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p9_0_13 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p9_0_13_valid : cap_adv330B1Span1p9_0_13.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p9_0_13) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p9_0_14 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p9_0_14_valid : cap_adv330B1Span1p9_0_14.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p9_0_14) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span1p9_0 : ChartReplay 64 123 15 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span1N64 (by decide) (27/19:ℚ) 9581336969167481620353259541516173781424725814998153368294885486969093624528713541415918193754965629834598462178609303513352056035033716822277680958706345808950428016999311260067516118239810894015541545889715445409463758974523358401120790762542929264898114534635221084801399461503185232224252256663820343173813533831894942511718920758014579781311578759773885215343106814777987930839330160229550112990749996209485477066675662156109642420306841890070832796491133129011854313088609620693215721029956594067385993830448718959745286359333290601520765160519792368216574191451572821359362232713096792291202879188744867188869664934236031470900698158351962165289621424724440594420009248725347522788307453490014226815934608959290802268468376144634907591626005360896641074884702354343895156436215115659380258175916933245198816682834098497405139660391046783758978851188651063080624560513924266304908844959963033614820397658460743440983518843119061347516810112206721217192982638799065817522594399474696105012207830203679767326247819375918586717350828647474631859102848842282119982084715251052742097140770329078094218209472942457380630359294030489621305571025547570273373571815675491354352381801125273139961384014606671271132810600423814210863294970128000728177608158434808069400028640232110482480882096658424104331153453001907706669852457244299933489018586453388532821873206888719811022931482048301709309647265545499655528030093472703159474711290695714335162439471691558225666768158694116156592541178399406612754231951491639103441589687737445889104219814732708386184082158400582981869005330209081771420593619527203320054054869936729020457581891077773474359247705558691052058952769015489473284002664733051427438992191598408086993058048851507397625290389492602322300736134639345166065454866934909500677730507691363728343632497326579011851869773052569030926230570486935072297425996645832174697059558887741715830149645270184404357316991846505846301979213014820533712181065618087377810685326825865905651974893916466169420120037090480086429228612644190163294049782926214645445162013929461217793867151252713578234146817519138068378022127856438197543710973927156233967112601429903890518041024867221865965458902188093563689460668483186656938234260149227035039778380647118958345405338627936365696715932780843972795827992874349504395819614056503574228155311803520887837057480947557392248064925000438917706409529932451112003832510500112487616262333852027353916391426777470007011422300505514646806152668860216394695111631745751207688768538464520620325472376108128042866054166714058654668770728274618650119305155997574023911052031325514387373714358452123833328240499080693174344960417317664039332044719776422158634845427141207580013343893093899322246886888569511311798421970518523294967233126103560158189897134517362904377295721003373523730881777188991299439548917140637859828311211290679805880223770771679999068304578462090699144174140211981183510022430375871350939552735398949926465126151596849171032523041143037126856701455528676452243580426060109576163050323529026790899366064373947857169048673243829797282154379846580530555320438360208643748259462771557399847699619380303706743641980845622567920120124903745 j.val
  caps := ![cap_adv330B1Span1p9_0_0,cap_adv330B1Span1p9_0_1,cap_adv330B1Span1p9_0_2,cap_adv330B1Span1p9_0_3,cap_adv330B1Span1p9_0_4,cap_adv330B1Span1p9_0_5,cap_adv330B1Span1p9_0_6,cap_adv330B1Span1p9_0_7,cap_adv330B1Span1p9_0_8,cap_adv330B1Span1p9_0_9,cap_adv330B1Span1p9_0_10,cap_adv330B1Span1p9_0_11,cap_adv330B1Span1p9_0_12,cap_adv330B1Span1p9_0_13,cap_adv330B1Span1p9_0_14]
  extra := asRow 0 0

private def leaf_adv330B1Span1p9_0_0 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3737309671791909634937358803164342386148246110296271342835060773620834070911622592608998639587760160081829584687378820985586157776926742577495965090446094957791964773732377744661958147731920469355558324410650658764130772023418872897390032326230272 (-10761276690796713/2500000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_1 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3699072750481432744334215802933395483634969641582151799891872794841303353643367280280080067316814169134360481805644331248783665815065125035734455868961322453884629228040846487436298134448841104256811550832034466877863872750598472098611756410912898 (-106511764668643437/25000000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_2 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3720108590872766340583438014286927859565233394078792594818624778664160132730847822465065004873400056972331704665773241123840703733083330704137723223960462399861467381408885099584729827182156220574092430063402180788247906403320432491094970554908928 (-214234948692378561/50000000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_3 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3729557323605744806904935775902440617750225295613187810083052839772680558749002398800291143700063669031366130218281171706329773831893749248452130809039671172997174430642489680266033795120009073080673890550744707572806034650803793927564920119472256 (-536947725452502171/125000000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_4 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3722061199083550805118930621217807861343873847514119299085497617607258950964588465627094634538356994014913425298248366740035055256162666556277166219096463219744792222639336625554815792614938083544187741533176013159943733797398830982349047449780480 (-1071737010441878469/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_5 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3520511528752293920283557170019827084281653166712197458125579237744421694426519720582817934388111941233559868392129220564696144707092192608576756897912754980696038550190840082633046237059389118983883275191887030651492860032780225974032028631154818 (-5068512110289927/1250000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_6 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3622531420261277472903595314965130352970777621680708577191472664943544322257900049394847133028915821399977501997491169991534296338974816964844969342968345031968241294179563752513611003615931377555019375509262186493657976149489929035232248782184576 (-32596193884600083/7812500000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_7 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3628214079280110982408081588292068110371034068263986036802165433377210171549352826234033578418856068035629706998005324735679603575600633640754289948051276554188261820662117610859486202382988275750463003795189653390407645501644841552265685415325830 (-522357253574073141/125000000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_8 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3729641377053302985960010845552689286261213633917520032428683997952652617131940253954852272555012291125038742538738849982923710285798946288017458500876634734829966118660528279952257256867032655537219721917564832101450155159413818620360957863920138 (-268479913312880241/62500000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_9 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3717494859449733779682950872406279686997821624287545764578868073849986968216002061129204153577709869002457989813696259690608274412674723197699597041850131305276399230940017278383239804115751250086518371243433412642044347403127056882313354753196164 (-1070422140881470473/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_10 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3628379659622883699783829756477711129782636907199022311843754516060667418238680645397850421831463454897494800706419646006023154317629243843233960991385638952977735719828186397632907470524005827052660556799012086373388186722447861957051049309393030 (-52238108054495793/12500000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_11 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3616304797127536431307438567396325029491118347121000017708046507866758555024604343510375492141051126802114137133887685470639791587476197677579879120309891260649068455355453059262099827417149056268893314072857280953949372333007535711493301723464204 (-52064265466204107/12500000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_12 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3683822975426504732045984431154348892006692349709559195455278437193289655142445927157216664626986490661140877712678777129523935646845312991785385182760687492303602485121899473112386539189544509232950276725688999594246632844566943283541694564794880 (-1060726607486128509/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_13 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3579715682836853955549316732218715023129517848071622977426238088569692081501428862970043373942814810488977570361313853295774572335872168806419542647854314596444047239415193892410912810217722882025001300351018796471222633450373673337938030346788997 (-515374875855646233/125000000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_14 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3736353306612487390385217659200659817306325738073708297658656553591230251212383592837837957260620456046827371163665993472218580417086008233224429896040251918421466622390372148822203825226177998981553121562519717254408893128923848031511007566758400 (-215170457871097771947/50000000000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_15 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3721624522278990782193187303635310095422575576350288387923661202841135093370747524021752088524170502891953910476090319561896870669593458610144112017081018819746608742836098476636000277388839395877905933324296178272577064731564191782880480072470661 (-214322246025808124199/50000000000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_16 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3586848895464152544573323101126798240608744788860866853324370647410729786057292878163685376496590075235484150564275941096946699249369556231797143007355430345814669090142942768459825457823970741530983520693965039639955611614755443628954672609886731 (-10328037156198801537/2500000000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_17 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3224745262895994737459837751250716583618049933463967416354075306374192668732482316145850592121983872070430819953018686503841128576295498547401575813792679959441836697767579652148887947139079653704320181377582809554527494503843000335425339638423682 (-1069514441372389479/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_18 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 3311217298267356103074657169989348085739066026560878159138157195360291489283001666149571506596442981229571726607612316813302542317364032368695899046976117737363707788253105498221600210361094810421154257496901119696037735922436447356384310536024199 (-268688321101744641207/62500000000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_19 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 2457393209451152703926787123234414277144054067710677708098508619941770832043091496797844095989036297684602645543988638728782686723981533780420182837439422945605199046447321864203611867517720303249753114904023242135915051802143627838521357693980802 (-535899394679643278079/125000000000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_20 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 2461352186739086638626966185083210564315196611159585635283858900119411381309726432956119044482860376815677192670743337894888519289655637759595822619109019040371305205277561685155657195251950148512103748070503132741795876547380983891895890488066315 (-1075559486237452863/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p9_0_21 : ReplayLeaf 123 15 := (decodeReplayLeaf 16 1914731206690415221526885477366322988646040178202403713111188774617056646661828660133383036293801447630980006176989668906840690102070828495001252158342901957436431267733749962455449688527009663613899948502913353242228084178836435546379998644531329 (-1073838462545959214433/250000000000000000000:ℚ) true)

private def tree_adv330B1Span1p9_0 : ChartTree 123 15 :=
  .split 2 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 0 false
            (.split 0 true
              (.split 2 true
                (.split 1 false
                  (.split 2 false
                    (.split 1 true
                      (.leaf leaf_adv330B1Span1p9_0_0)
                      (.leaf leaf_adv330B1Span1p9_0_1))
                    (.leaf leaf_adv330B1Span1p9_0_2))
                  (.leaf leaf_adv330B1Span1p9_0_3))
                (.leaf leaf_adv330B1Span1p9_0_4))
              (.leaf leaf_adv330B1Span1p9_0_5))
            (.leaf leaf_adv330B1Span1p9_0_6))
          (.leaf leaf_adv330B1Span1p9_0_7))
        (.leaf leaf_adv330B1Span1p9_0_8))
      (.split 1 true
        (.leaf leaf_adv330B1Span1p9_0_9)
        (.split 2 true
          (.leaf leaf_adv330B1Span1p9_0_10)
          (.leaf leaf_adv330B1Span1p9_0_11))))
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv330B1Span1p9_0_12)
          (.leaf leaf_adv330B1Span1p9_0_13))
        (.split 1 true
          (.leaf leaf_adv330B1Span1p9_0_14)
          (.leaf leaf_adv330B1Span1p9_0_15)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv330B1Span1p9_0_16)
          (.leaf leaf_adv330B1Span1p9_0_17))
        (.split 1 true
          (.leaf leaf_adv330B1Span1p9_0_18)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv330B1Span1p9_0_19)
              (.leaf leaf_adv330B1Span1p9_0_20))
            (.leaf leaf_adv330B1Span1p9_0_21)))))

private theorem support_adv330B1Span1p9_0 : ∀ j, ((model_adv330B1Span1p9_0.support j).witness).Valid supportGridAdverse375BLower330B1Span1N64 (27/19:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span1p9_0_0_valid : leaf_adv330B1Span1p9_0_0.Valid model_adv330B1Span1p9_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_adv330B1Span1p9_0_0 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_1_valid : leaf_adv330B1Span1p9_0_1.Valid model_adv330B1Span1p9_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B1Span1p9_0_1 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_2_valid : leaf_adv330B1Span1p9_0_2.Valid model_adv330B1Span1p9_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B1Span1p9_0_2 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_3_valid : leaf_adv330B1Span1p9_0_3.Valid model_adv330B1Span1p9_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B1Span1p9_0_3 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_4_valid : leaf_adv330B1Span1p9_0_4.Valid model_adv330B1Span1p9_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true true) leaf_adv330B1Span1p9_0_4 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_5_valid : leaf_adv330B1Span1p9_0_5.Valid model_adv330B1Span1p9_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv330B1Span1p9_0_5 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_6_valid : leaf_adv330B1Span1p9_0_6.Valid model_adv330B1Span1p9_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv330B1Span1p9_0_6 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_7_valid : leaf_adv330B1Span1p9_0_7.Valid model_adv330B1Span1p9_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv330B1Span1p9_0_7 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_8_valid : leaf_adv330B1Span1p9_0_8.Valid model_adv330B1Span1p9_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv330B1Span1p9_0_8 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_9_valid : leaf_adv330B1Span1p9_0_9.Valid model_adv330B1Span1p9_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv330B1Span1p9_0_9 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_10_valid : leaf_adv330B1Span1p9_0_10.Valid model_adv330B1Span1p9_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv330B1Span1p9_0_10 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_11_valid : leaf_adv330B1Span1p9_0_11.Valid model_adv330B1Span1p9_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv330B1Span1p9_0_11 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_12_valid : leaf_adv330B1Span1p9_0_12.Valid model_adv330B1Span1p9_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false) leaf_adv330B1Span1p9_0_12 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_13_valid : leaf_adv330B1Span1p9_0_13.Valid model_adv330B1Span1p9_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv330B1Span1p9_0_13 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_14_valid : leaf_adv330B1Span1p9_0_14.Valid model_adv330B1Span1p9_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv330B1Span1p9_0_14 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_15_valid : leaf_adv330B1Span1p9_0_15.Valid model_adv330B1Span1p9_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv330B1Span1p9_0_15 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_16_valid : leaf_adv330B1Span1p9_0_16.Valid model_adv330B1Span1p9_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) leaf_adv330B1Span1p9_0_16 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_17_valid : leaf_adv330B1Span1p9_0_17.Valid model_adv330B1Span1p9_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) leaf_adv330B1Span1p9_0_17 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_18_valid : leaf_adv330B1Span1p9_0_18.Valid model_adv330B1Span1p9_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv330B1Span1p9_0_18 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_19_valid : leaf_adv330B1Span1p9_0_19.Valid model_adv330B1Span1p9_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B1Span1p9_0_19 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_20_valid : leaf_adv330B1Span1p9_0_20.Valid model_adv330B1Span1p9_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_adv330B1Span1p9_0_20 (by decide +kernel)
private theorem leaf_adv330B1Span1p9_0_21_valid : leaf_adv330B1Span1p9_0_21.Valid model_adv330B1Span1p9_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p9_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_adv330B1Span1p9_0_21 (by decide +kernel)

private theorem valid_adv330B1Span1p9_0 : tree_adv330B1Span1p9_0.Valid model_adv330B1Span1p9_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B1Span1p9_0_0_valid,leaf_adv330B1Span1p9_0_1_valid⟩,leaf_adv330B1Span1p9_0_2_valid⟩,leaf_adv330B1Span1p9_0_3_valid⟩,leaf_adv330B1Span1p9_0_4_valid⟩,leaf_adv330B1Span1p9_0_5_valid⟩,leaf_adv330B1Span1p9_0_6_valid⟩,leaf_adv330B1Span1p9_0_7_valid⟩,leaf_adv330B1Span1p9_0_8_valid⟩,⟨leaf_adv330B1Span1p9_0_9_valid,⟨leaf_adv330B1Span1p9_0_10_valid,leaf_adv330B1Span1p9_0_11_valid⟩⟩⟩,⟨⟨⟨leaf_adv330B1Span1p9_0_12_valid,leaf_adv330B1Span1p9_0_13_valid⟩,⟨leaf_adv330B1Span1p9_0_14_valid,leaf_adv330B1Span1p9_0_15_valid⟩⟩,⟨⟨leaf_adv330B1Span1p9_0_16_valid,leaf_adv330B1Span1p9_0_17_valid⟩,⟨leaf_adv330B1Span1p9_0_18_valid,⟨⟨leaf_adv330B1Span1p9_0_19_valid,leaf_adv330B1Span1p9_0_20_valid⟩,leaf_adv330B1Span1p9_0_21_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B1Span1p9_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span1p9_0.orders model_adv330B1Span1p9_0.signs := by
    simpa only [model_adv330B1Span1p9_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span1p9_0.orders model_adv330B1Span1p9_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span1p9_0.orders model_adv330B1Span1p9_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span1p9_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span1p9_0_0_valid
    · exact cap_adv330B1Span1p9_0_1_valid
    · exact cap_adv330B1Span1p9_0_2_valid
    · exact cap_adv330B1Span1p9_0_3_valid
    · exact cap_adv330B1Span1p9_0_4_valid
    · exact cap_adv330B1Span1p9_0_5_valid
    · exact cap_adv330B1Span1p9_0_6_valid
    · exact cap_adv330B1Span1p9_0_7_valid
    · exact cap_adv330B1Span1p9_0_8_valid
    · exact cap_adv330B1Span1p9_0_9_valid
    · exact cap_adv330B1Span1p9_0_10_valid
    · exact cap_adv330B1Span1p9_0_11_valid
    · exact cap_adv330B1Span1p9_0_12_valid
    · exact cap_adv330B1Span1p9_0_13_valid
    · exact cap_adv330B1Span1p9_0_14_valid
  have hExtra : model_adv330B1Span1p9_0.extra.eval (chartPoint p X)≤model_adv330B1Span1p9_0.extra.bound := by
    simp only [model_adv330B1Span1p9_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span1p9_0.signs i (model_adv330B1Span1p9_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span1p9_0 p (67/20 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridAdverse375BLower330B1Span1N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span1N64,support_adv330B1Span1p9_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span1p9_0 valid_adv330B1Span1p9_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(27/8 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,true]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B1Span1p9_0 p ha hb X h

#print axioms solution
