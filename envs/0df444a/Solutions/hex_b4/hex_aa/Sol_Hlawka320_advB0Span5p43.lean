-- Prove2me | solution 1 for Hlawka320.advB0Span5p43
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:40:48.02919+00:00
-- url     : https://prove2.me/submissions/54066ef6-9838-40e3-8e38-a0c6a06547fa

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226475851839, 10226475851842), (10454505610640, 10454505610643), (10684076151220, 10684076151223),
  (10915174654182, 10915174654185), (11147788594375, 11147788594378), (11381905729965, 11381905729968), (11617514092054, 11617514092057),
  (11854601974822, 11854601974825), (12093157926166, 12093157926169), (12333170738780, 12333170738783), (12574629441684, 12574629441687),
  (12817523292139, 12817523292142), (13061841767953, 13061841767956), (13307574560137, 13307574560140), (13554711565900, 13554711565903),
  (13803242881960, 13803242881963), (14053158798148, 14053158798151), (14304449791305, 14304449791308), (14557106519430, 14557106519433),
  (14811119816092, 14811119816095), (15066480685071, 15066480685074), (15323180295226, 15323180295229), (15581209975580, 15581209975583),
  (15840561210599, 15840561210602), (16101225635668, 16101225635671), (16363195032746, 16363195032749), (16626461326191, 16626461326194),
  (16891016578756, 16891016578759), (17156852987731, 17156852987734), (17423962881236, 17423962881239), (17692338714660, 17692338714663),
  (17961973067225, 17961973067228), (18232858638681, 18232858638684), (18504988246130, 18504988246133), (18778354820949, 18778354820952),
  (19052951405840, 19052951405843), (19328771151976, 19328771151979), (19605807316250, 19605807316253), (19884053258622, 19884053258625),
  (20163502439554, 20163502439557), (20444148417536, 20444148417539), (20725984846694, 20725984846697), (21009005474483, 21009005474486),
  (21293204139446, 21293204139449), (21578574769061, 21578574769064), (21865111377648, 21865111377651), (22152808064349, 22152808064352),
  (22441659011168, 22441659011171), (22731658481081, 22731658481084), (23022800816196, 23022800816199), (23315080435982, 23315080435985),
  (23608491835537, 23608491835540), (23903029583930, 23903029583933), (24198688322572, 24198688322575), (24495462763653, 24495462763656),
  (24793347688615, 24793347688618), (25092337946677, 25092337946680), (25392428453399, 25392428453402), (25693614189292, 25693614189295),
  (25995890198462, 25995890198465), (26299251587302, 26299251587305), (26603693523212, 26603693523215), (26909211233362, 26909211233365),
  (27215800003486, 27215800003489)
]

def supportGridAdverse375BLower320B0Span5N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B0Span5N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span5N64 : supportGridAdverse375BLower320B0Span5N64.Valid (13/9:ℚ) (13/9:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (16/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (75580566273/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1677567971093/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (388080566273/312500000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(388080566273/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(16/5:ℚ)) ⟨388080566273, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14096146091829/10000000000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14096146091829/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(16/5:ℚ)) ⟨14096146091829, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (16/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58151/50000:ℚ),(2309949/1000000:ℚ),(709413/1000000:ℚ),(75580566273/312500000000:ℚ),(1677567971093/10000000000000:ℚ)⟩
private def cap_adv320B0Span5p43_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_0_0_valid : cap_adv320B0Span5p43_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p43_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_0_1_valid : cap_adv320B0Span5p43_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p43_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_0_2_valid : cap_adv320B0Span5p43_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p43_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4118775260887/5000000000000:ℚ),(10452569/25000000:ℚ),(137369/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_0_3_valid : cap_adv320B0Span5p43_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p43_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_0_4_valid : cap_adv320B0Span5p43_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p43_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(14659007/50000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_0_5_valid : cap_adv320B0Span5p43_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p43_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1627757/25000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_0_6_valid : cap_adv320B0Span5p43_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p43_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2002757898077/2500000000000:ℚ),(20791023/50000000:ℚ),(10890907/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_0_7_valid : cap_adv320B0Span5p43_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p43_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(35100805953/40000000000:ℚ),(31057257/100000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_0_8_valid : cap_adv320B0Span5p43_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p43_0_9 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(50330731/100000000:ℚ),(35522297/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_0_9_valid : cap_adv320B0Span5p43_0_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_0_9) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p43_0_10 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7162248622417/10000000000000:ℚ),(10512659/20000000:ℚ),(5262677/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_0_10_valid : cap_adv320B0Span5p43_0_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_0_10) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p43_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_0_11_valid : cap_adv320B0Span5p43_0_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_0_11) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p43_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_0_12_valid : cap_adv320B0Span5p43_0_12.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_0_12) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p43_0_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_0_13_valid : cap_adv320B0Span5p43_0_13.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_0_13) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p43_0_14 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_0_14_valid : cap_adv320B0Span5p43_0_14.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_0_14) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p43_0 : ChartReplay 64 100 15 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 298544417325122003022144866917706631502814302915867054384914440796496601625823262341266537183761607415874696123270146856243878005697070739563766628776865483250412402262485329006112551847562488238734259717022802157290464277635618045864377154044724452481372357851179865522510631755583817705762039630903765078189756959528864684482577343085710650706109026987567407814050546800472983627678323167404600417333823353034562261333117412128543925809228991874357703491994854900307183335373257077266587435691752005737268770452703057286504220953292713432110403474717649744544299452723421624138544126956722732680205176493318767211944655825828459877745282579414631449582171177325364842048641774397040004094835076520350100476976251337578337546807265182235892901545174562111077685133977367987156589589565534230238569343198704572197030217234267419278623298385057062840545339759117739808208984176226883188112486830405214955196513687002886031863084164842014417964652070091052308160662238366150876960035367790428547372007908374890497539267020006116845302464488931549484598160831517445393301777658705443643207742557786374347240847180514974269926737996748266086548357710155884107236711887831041048374920958859999139518054801410178879914390559369501689833508433330444312782407559326024787900621959491587861955543910235664693629291719112804768375477879310248535215403710841362056877688750889406523095246113338946747608588916235079744648821691276842770682662948656762944112435872305514627633323101194098547516636287001683813574314871147630779082541019490945648051502711666475887580288957216253941261141754682094390574628791442885435582914174176086589179965748423172589611075666675738869505831522530446310524613735090961283463216270347829926339778226605609054199930139196988555028645898300578450199162619638542971654751265224085797457883354112410951596632530805480418126382978359348491882933273994430754605663581674656824712780343976270974287441624548631980318043893879817152869992193287332252918183987661678394712428418937050120365509704007470082667371174535053874097049166822363863799283921656322607284764972432812093850381073032971519501751331748465642755043384705309321387297588169623372952814345595086450594113672037353107024748302537560495952458740768120515459068602846905858662214958699794453820850799777297534049602427374777924952802375243739264563088571890301913055194074468434781355282996221179298775224276696003624768123165269257012686341150262421763192246114491348581898148642627452489923082769141028593135532263493101687468087388360441989608867788854329287818001991155619228973396430718480308030668060790 j.val
  caps := ![cap_adv320B0Span5p43_0_0,cap_adv320B0Span5p43_0_1,cap_adv320B0Span5p43_0_2,cap_adv320B0Span5p43_0_3,cap_adv320B0Span5p43_0_4,cap_adv320B0Span5p43_0_5,cap_adv320B0Span5p43_0_6,cap_adv320B0Span5p43_0_7,cap_adv320B0Span5p43_0_8,cap_adv320B0Span5p43_0_9,cap_adv320B0Span5p43_0_10,cap_adv320B0Span5p43_0_11,cap_adv320B0Span5p43_0_12,cap_adv320B0Span5p43_0_13,cap_adv320B0Span5p43_0_14]
  extra := asRow 0 0

private def leaf_adv320B0Span5p43_0_0 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 416414688983337947619540338581044081454748564307403269059895479803646446528710203291781167232361463798165299249929104006998904632291356342163514776117318302029108558838047776799681808630852854031283830295725308275355725967650084571402619985789184 (-247973340660338842881/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_1 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 1011947560510899503333699108044317044964428861690457686819396098225807721333015513981336987122086256260737739181842643717946808725418475791258476417252846416058388657012631570231772657677001480147208834037809185089201010512482859528032251662864514 (-992888158401972875667/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_2 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 1410652002441928938557622151323540424018725498479125148382218499547069825949240842850778787397309492686737379194856567261180589696293905774332926289489291232363032865810306649824400158484737148478467815555415356372696398607035714833499755336192130 (-992057668762962281523/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_3 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 755868795620473575293955866036363297426730903860057836415854090906289145158390392184467733950167488572626866901594585606669386188044627545230106801335661796757855258826252488099751588025738526030189182709656476342501166224353052499325684389822721 (-99401163318898651803/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_4 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 763089239420958805303939121339750608866517976909514580848259508979779793988662908090665188494298907095802925344187904462981552825981660650591575476805193696513209925258394053266480236514728065645622534815292885071718555632003340192725314706219267 (-991588977359690451723/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_5 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 595672587986055617473463813776005280801874393814206975722625556477456426714169235667444809135398868707321177475858647066779733009485483955625793351767873372443032123594014385424049636531629200882568928515571303839352885977747858802433221902725250 (-988009466055708920337/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_6 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 628454239988632470920499191599997173575753971953865836596187396307651277258178683999605370253257451878312986115395870274398483811838313191236717433697127288121869561721648828816412505081971755142377194063297614155165878711916109997484712118718727 (-991870762195387273659/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_7 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 425214123810915474591153134437973045127741386915853592793504290014915012539755118130016490173540866019171317848266873181322293819476655635840172661899684712002785306623738464206990015928498006107067163216195164007893509292381166145169319492849793 (-98304611572972605081/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_8 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 994271800314316032466636173841470103263124463479026500286613406295274394002860206365437099061459837497264513044655290250098172224126167644606604738001876038204746545960015707229465687412713764365119569962946165395565117934788447120664834119889162 (-1984053758650918681011/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_9 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 3323828128469676715724022652770283905549241224598657851604860848033434364236987928045571190100677818422852418810025484697191661984037266315114363041560292349703329126122501951663306948112743674829103023266632534461284842604679185078891333750014082 (-957209372397626613/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_10 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 3452768200778490357015478164974682674054880924999854982788575047186722578424649019184798467621149282523857301410667845558703027261130902853096149808155351491122859290648263752090036149109140101613788546586133913604870133150606951444879157194707074 (-994196300465186193/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_11 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 3252565886113578131422934803343822979695645855388234173896109309831121528187408513062650108311988939699812747162422674604584702471365114300560843887084953747433573663767951312525424796804486474390486457170069197750581954266591578737206154356179074 (-986088269810438829/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_12 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 2802616086262259190039837471225680926040642242255032444784248984664494356009031756884171084234584355788932738452349921230328071598897392204734639827009574991096031747743465306381275213525433815615886051199173438657509697974512864852757895960162434 (-952686552112624719/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_13 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 3388795400544098548545171290846705513123926086097527870980325026202133947303824498183969083188420516889227791689500770623861319729135580472619258981393408356204842002203807261984159677975896604391632998108633524251692721199361698594913599888822402 (-394971207802875768069/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_14 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 1926030339475449846777944914988320054791852936960204295716012661891848777669154713099247495354728486556657342157551294016644178363505107943972201439299419302693606948285789650794641509711780450488596394159054856235262341162701480348765539450601602 (-98202159602736462801/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_15 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 1990975393517405246582324496928559148556074157726183149638972439693590194737480037705550519804688642101923889723516729557073897157340955787460563863206549226683616137662705986104139856501656346588049645593382051969179308350606432925742479910306061 (-245334884595213892287/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_16 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 1593865961476265604757649133127738719250232058480876920814540568640948489542334963677401558917038248255548502263967942194957963118690049817519240351877960967454669128537492346698820215142427939577518092214904767383272963067082434219402477131464973 (-492024097835511011913/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_17 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 1224988928590871394888702496604000774119504422522394471430995252008166927573804238597139820320284006160757125460498046381449980769799677405632681770542524509951407491174148043633542867289050243569852965513332685616893309747309110367943187265945869 (-247051345339153314807/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_18 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 987154267939707092127688644949626443901255106188755936759238413273906473227818163814127183029012514904284679712932042720191236629318136847892503890868472785650235280996624475527254543783403626914157135643203421881874968175346876660110927101309197 (-248120983004053053891/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_19 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 2909472398036521841030991488837165169937123255264004479120569901538957647776645246287033249873921693296451734342223288210237538890059461549360540864143812501763750104583274040065257864340496484335084185739052458135511028672646286311471955395326081 (-418879364765820757473/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_0_20 : ReplayLeaf 100 15 := (decodeReplayLeaf 16 2897611667364036827201554974628479061087321470511505535456254491274253902882899762057896473696822946924453873133341266925786147167048862521901376740251663841671849810182915472840011192437083130291901665774348062842638846192056594743696291819991169 (-921385092884619105741/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p43_0 : ChartTree 100 15 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv320B0Span5p43_0_0)
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv320B0Span5p43_0_1)
              (.leaf leaf_adv320B0Span5p43_0_2))
            (.split 2 true
              (.leaf leaf_adv320B0Span5p43_0_3)
              (.split 2 false
                (.split 0 true
                  (.split 1 true
                    (.leaf leaf_adv320B0Span5p43_0_4)
                    (.leaf leaf_adv320B0Span5p43_0_5))
                  (.leaf leaf_adv320B0Span5p43_0_6))
                (.split 0 false
                  (.leaf leaf_adv320B0Span5p43_0_7)
                  (.leaf leaf_adv320B0Span5p43_0_8))))))
        (.leaf leaf_adv320B0Span5p43_0_9))
      (.split 2 false
        (.leaf leaf_adv320B0Span5p43_0_10)
        (.split 2 true
          (.leaf leaf_adv320B0Span5p43_0_11)
          (.split 0 false
            (.leaf leaf_adv320B0Span5p43_0_12)
            (.leaf leaf_adv320B0Span5p43_0_13)))))
    (.split 0 false
      (.leaf leaf_adv320B0Span5p43_0_14)
      (.split 1 false
        (.split 2 false
          (.leaf leaf_adv320B0Span5p43_0_15)
          (.split 2 true
            (.leaf leaf_adv320B0Span5p43_0_16)
            (.split 1 true
              (.split 2 false
                (.leaf leaf_adv320B0Span5p43_0_17)
                (.leaf leaf_adv320B0Span5p43_0_18))
              (.leaf leaf_adv320B0Span5p43_0_19))))
        (.leaf leaf_adv320B0Span5p43_0_20)))

private theorem support_adv320B0Span5p43_0 : ∀ j, ((model_adv320B0Span5p43_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p43_0_0_valid : leaf_adv320B0Span5p43_0_0.Valid model_adv320B0Span5p43_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv320B0Span5p43_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_1_valid : leaf_adv320B0Span5p43_0_1.Valid model_adv320B0Span5p43_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true false) leaf_adv320B0Span5p43_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_2_valid : leaf_adv320B0Span5p43_0_2.Valid model_adv320B0Span5p43_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_adv320B0Span5p43_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_3_valid : leaf_adv320B0Span5p43_0_3.Valid model_adv320B0Span5p43_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_adv320B0Span5p43_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_4_valid : leaf_adv320B0Span5p43_0_4.Valid model_adv320B0Span5p43_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 2 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 2 false false).bisect 0 true false).bisect 1 true false) leaf_adv320B0Span5p43_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_5_valid : leaf_adv320B0Span5p43_0_5.Valid model_adv320B0Span5p43_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span5p43_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_6_valid : leaf_adv320B0Span5p43_0_6.Valid model_adv320B0Span5p43_0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 2 false false).bisect 0 true true) leaf_adv320B0Span5p43_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_7_valid : leaf_adv320B0Span5p43_0_7.Valid model_adv320B0Span5p43_0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 2 false true).bisect 0 false false) leaf_adv320B0Span5p43_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_8_valid : leaf_adv320B0Span5p43_0_8.Valid model_adv320B0Span5p43_0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 2 false true).bisect 0 false true) leaf_adv320B0Span5p43_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_9_valid : leaf_adv320B0Span5p43_0_9.Valid model_adv320B0Span5p43_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv320B0Span5p43_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_10_valid : leaf_adv320B0Span5p43_0_10.Valid model_adv320B0Span5p43_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_adv320B0Span5p43_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_11_valid : leaf_adv320B0Span5p43_0_11.Valid model_adv320B0Span5p43_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv320B0Span5p43_0_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_12_valid : leaf_adv320B0Span5p43_0_12.Valid model_adv320B0Span5p43_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false) leaf_adv320B0Span5p43_0_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_13_valid : leaf_adv320B0Span5p43_0_13.Valid model_adv320B0Span5p43_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true) leaf_adv320B0Span5p43_0_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_14_valid : leaf_adv320B0Span5p43_0_14.Valid model_adv320B0Span5p43_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_adv320B0Span5p43_0_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_15_valid : leaf_adv320B0Span5p43_0_15.Valid model_adv320B0Span5p43_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_adv320B0Span5p43_0_15 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_16_valid : leaf_adv320B0Span5p43_0_16.Valid model_adv320B0Span5p43_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv320B0Span5p43_0_16 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_17_valid : leaf_adv320B0Span5p43_0_17.Valid model_adv320B0Span5p43_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 2 false false) leaf_adv320B0Span5p43_0_17 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_18_valid : leaf_adv320B0Span5p43_0_18.Valid model_adv320B0Span5p43_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span5p43_0_18 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_19_valid : leaf_adv320B0Span5p43_0_19.Valid model_adv320B0Span5p43_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv320B0Span5p43_0_19 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_0_20_valid : leaf_adv320B0Span5p43_0_20.Valid model_adv320B0Span5p43_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false true) leaf_adv320B0Span5p43_0_20 (by decide +kernel)

private theorem valid_adv320B0Span5p43_0 : tree_adv320B0Span5p43_0.Valid model_adv320B0Span5p43_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p43_0_0_valid,⟨⟨leaf_adv320B0Span5p43_0_1_valid,leaf_adv320B0Span5p43_0_2_valid⟩,⟨leaf_adv320B0Span5p43_0_3_valid,⟨⟨⟨leaf_adv320B0Span5p43_0_4_valid,leaf_adv320B0Span5p43_0_5_valid⟩,leaf_adv320B0Span5p43_0_6_valid⟩,⟨leaf_adv320B0Span5p43_0_7_valid,leaf_adv320B0Span5p43_0_8_valid⟩⟩⟩⟩⟩,leaf_adv320B0Span5p43_0_9_valid⟩,⟨leaf_adv320B0Span5p43_0_10_valid,⟨leaf_adv320B0Span5p43_0_11_valid,⟨leaf_adv320B0Span5p43_0_12_valid,leaf_adv320B0Span5p43_0_13_valid⟩⟩⟩⟩,⟨leaf_adv320B0Span5p43_0_14_valid,⟨⟨leaf_adv320B0Span5p43_0_15_valid,⟨leaf_adv320B0Span5p43_0_16_valid,⟨⟨leaf_adv320B0Span5p43_0_17_valid,leaf_adv320B0Span5p43_0_18_valid⟩,leaf_adv320B0Span5p43_0_19_valid⟩⟩⟩,leaf_adv320B0Span5p43_0_20_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p43_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p43_0.orders model_adv320B0Span5p43_0.signs := by
    simpa only [model_adv320B0Span5p43_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p43_0.orders model_adv320B0Span5p43_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p43_0.orders model_adv320B0Span5p43_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p43_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p43_0_0_valid
    · exact cap_adv320B0Span5p43_0_1_valid
    · exact cap_adv320B0Span5p43_0_2_valid
    · exact cap_adv320B0Span5p43_0_3_valid
    · exact cap_adv320B0Span5p43_0_4_valid
    · exact cap_adv320B0Span5p43_0_5_valid
    · exact cap_adv320B0Span5p43_0_6_valid
    · exact cap_adv320B0Span5p43_0_7_valid
    · exact cap_adv320B0Span5p43_0_8_valid
    · exact cap_adv320B0Span5p43_0_9_valid
    · exact cap_adv320B0Span5p43_0_10_valid
    · exact cap_adv320B0Span5p43_0_11_valid
    · exact cap_adv320B0Span5p43_0_12_valid
    · exact cap_adv320B0Span5p43_0_13_valid
    · exact cap_adv320B0Span5p43_0_14_valid
  have hExtra : model_adv320B0Span5p43_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p43_0.extra.bound := by
    simp only [model_adv320B0Span5p43_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p43_0.signs i (model_adv320B0Span5p43_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p43_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p43_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p43_0 valid_adv320B0Span5p43_0
private def cap_adv320B0Span5p43_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_1_4_valid : cap_adv320B0Span5p43_1_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_1_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p43_1 : ChartReplay 64 14 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 153390014859398418300392467808527600021767987803928817909951972733899312590205660670611319459621334769793725185032258470768519651377259989040395884633704715023290530247214278194786001740015281629057631311286907585979045505812172275744628760380950166622539119295171009754264686485831932360688690442359799157617341628594215502552646928078666247362854068569687688221 j.val
  caps := ![cap_adv320B0Span5p43_0_0,cap_adv320B0Span5p43_0_12,cap_adv320B0Span5p43_0_14,cap_adv320B0Span5p43_0_1,cap_adv320B0Span5p43_1_4,cap_adv320B0Span5p43_0_11]
  extra := asRow 0 0

private def leaf_adv320B0Span5p43_1_0 : ReplayLeaf 14 6 := (decodeReplayLeaf 16 3011655707992974151168620449849178662711049775880002098984135994131013610389292093610502363474148172531821254431598466533830958468979110909384802949078295923321358846337846465607978785287024953350599484754552015649605034944465476602642723626455170 (-31061955624952761/7812500000000000:ℚ) true)
private def leaf_adv320B0Span5p43_1_1 : ReplayLeaf 14 6 := (decodeReplayLeaf 16 3317540659704236316915277439841605563279509907904308614127983081785868949723365246950124794708726520288376209529094605471843593873744553403991725103135378093415615532168016204629220709593158771843721873132867488587234684934281174116869243238350977 (-477629313531503961/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_1_2 : ReplayLeaf 14 6 := (decodeReplayLeaf 16 3226179901829387992516000970751792031882696788161843068085922958117779385280125270696117924047105231802678420244112428279843818916279313615808122174626448079191839393654851716051596085495289927779122482166164118834063207738041757207022199437877508 (-1814359426374788187/488281250000000000:ℚ) true)
private def leaf_adv320B0Span5p43_1_3 : ReplayLeaf 14 6 := (decodeReplayLeaf 16 3398247571472019280819219222078341927474598766298788582377088181174290833503434915895488350671117020491162700117107433661526470254504473165415425376655438146634772740063460905832112346541182119410430091510339443111288588529134669487671950488039554 (-1956994997399628043983/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p43_1 : ChartTree 14 6 :=
  .split 1 false
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv320B0Span5p43_1_0)
        (.leaf leaf_adv320B0Span5p43_1_1))
      (.leaf leaf_adv320B0Span5p43_1_2))
    (.leaf leaf_adv320B0Span5p43_1_3)

private theorem support_adv320B0Span5p43_1 : ∀ j, ((model_adv320B0Span5p43_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p43_1_0_valid : leaf_adv320B0Span5p43_1_0.Valid model_adv320B0Span5p43_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p43_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_1_1_valid : leaf_adv320B0Span5p43_1_1.Valid model_adv320B0Span5p43_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p43_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_1_2_valid : leaf_adv320B0Span5p43_1_2.Valid model_adv320B0Span5p43_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span5p43_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_1_3_valid : leaf_adv320B0Span5p43_1_3.Valid model_adv320B0Span5p43_1 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv320B0Span5p43_1_3 (by decide +kernel)

private theorem valid_adv320B0Span5p43_1 : tree_adv320B0Span5p43_1.Valid model_adv320B0Span5p43_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B0Span5p43_1_0_valid,leaf_adv320B0Span5p43_1_1_valid⟩,leaf_adv320B0Span5p43_1_2_valid⟩,leaf_adv320B0Span5p43_1_3_valid⟩

theorem middlePrimal_replay_adv320B0Span5p43_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p43_1.orders model_adv320B0Span5p43_1.signs := by
    simpa only [model_adv320B0Span5p43_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p43_1.orders model_adv320B0Span5p43_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p43_1.orders model_adv320B0Span5p43_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p43_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p43_0_0_valid
    · exact cap_adv320B0Span5p43_0_12_valid
    · exact cap_adv320B0Span5p43_0_14_valid
    · exact cap_adv320B0Span5p43_0_1_valid
    · exact cap_adv320B0Span5p43_1_4_valid
    · exact cap_adv320B0Span5p43_0_11_valid
  have hExtra : model_adv320B0Span5p43_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p43_1.extra.bound := by
    simp only [model_adv320B0Span5p43_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p43_1.signs i (model_adv320B0Span5p43_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p43_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p43_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p43_1 valid_adv320B0Span5p43_1
private def cap_adv320B0Span5p43_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p43_2_1_valid : cap_adv320B0Span5p43_2_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p43_2_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p43_2 : ChartReplay 64 15 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 13485529934903605539982067997091110164455821036622324587437863089390934200578423263281267007645547908422766896406267541613337960431827952158464562935724920266427546647498737869293199483588246464118210569298165851544960715020904336593702461206634858168041264764919158882402774377055963240888642676108958915415266678269300537384435118796055394308839370507510521405546411690806226052023397797 j.val
  caps := ![cap_adv320B0Span5p43_0_0,cap_adv320B0Span5p43_2_1,cap_adv320B0Span5p43_0_1,cap_adv320B0Span5p43_1_4,cap_adv320B0Span5p43_0_14]
  extra := asRow 0 0

private def leaf_adv320B0Span5p43_2_0 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 3105419451569070683244902191392553855107737178825097990091909826492603131809577515458502197956993227008185079887335639290460365229205062843782950619515658352997549059593783754426072161665273115853024239042650680650352224406161663499934979049111682 (-198143211627023516697/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_2_1 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 3317540659704236316915289009826794390845311322593709932252519138950061175575684811870991189010328556448909616548343375930369591625768169850758940664242075146678272714889380350580598517927124042944280280349356832667151563964324206239462668971536513 (-1910517210159464125221/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_2_2 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 3226179901829387992516000973575805990590914912168015674430521985431973635166807357820144594467169661116889571072582084746390633847358204824775866196337046388508566011128258935223775561929091807415156340886471196873006025496831373283892422278996227 (-1857904044826102056207/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p43_2_3 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 3398247571472019280819207640797097265070790512346596062216306649299548206431311423849428047269846327577335675366069538366734865627038812780397159340250225251288791483376820294993600523305102704180886353509040558560610397743121334856704415506038914 (-61156094186877590529/15625000000000000000:ℚ) true)

private def tree_adv320B0Span5p43_2 : ChartTree 15 5 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv320B0Span5p43_2_0)
        (.leaf leaf_adv320B0Span5p43_2_1))
      (.leaf leaf_adv320B0Span5p43_2_2))
    (.leaf leaf_adv320B0Span5p43_2_3)

private theorem support_adv320B0Span5p43_2 : ∀ j, ((model_adv320B0Span5p43_2.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p43_2_0_valid : leaf_adv320B0Span5p43_2_0.Valid model_adv320B0Span5p43_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p43_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_2_1_valid : leaf_adv320B0Span5p43_2_1.Valid model_adv320B0Span5p43_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p43_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_2_2_valid : leaf_adv320B0Span5p43_2_2.Valid model_adv320B0Span5p43_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span5p43_2_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p43_2_3_valid : leaf_adv320B0Span5p43_2_3.Valid model_adv320B0Span5p43_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p43_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span5p43_2_3 (by decide +kernel)

private theorem valid_adv320B0Span5p43_2 : tree_adv320B0Span5p43_2.Valid model_adv320B0Span5p43_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B0Span5p43_2_0_valid,leaf_adv320B0Span5p43_2_1_valid⟩,leaf_adv320B0Span5p43_2_2_valid⟩,leaf_adv320B0Span5p43_2_3_valid⟩

theorem middlePrimal_replay_adv320B0Span5p43_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p43_2.orders model_adv320B0Span5p43_2.signs := by
    simpa only [model_adv320B0Span5p43_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p43_2.orders model_adv320B0Span5p43_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p43_2.orders model_adv320B0Span5p43_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p43_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p43_0_0_valid
    · exact cap_adv320B0Span5p43_2_1_valid
    · exact cap_adv320B0Span5p43_0_1_valid
    · exact cap_adv320B0Span5p43_1_4_valid
    · exact cap_adv320B0Span5p43_0_14_valid
  have hExtra : model_adv320B0Span5p43_2.extra.eval (chartPoint p X)≤model_adv320B0Span5p43_2.extra.bound := by
    simp only [model_adv320B0Span5p43_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p43_2.signs i (model_adv320B0Span5p43_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p43_2 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p43_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p43_2 valid_adv320B0Span5p43_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,true]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p43_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p43_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p43_2 p ha hb X h

#print axioms solution
