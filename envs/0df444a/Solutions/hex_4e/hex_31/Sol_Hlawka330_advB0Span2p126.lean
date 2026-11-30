-- Prove2me | solution 1 for Hlawka330.advB0Span2p126
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:42:28.242665+00:00
-- url     : https://prove2.me/submissions/2c43e968-1c14-4223-b4f9-905d835c7926

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223477649556, 10223477649559), (10448423173084, 10448423173087), (10674823751849, 10674823751852),
  (10902666869347, 10902666869350), (11131940299822, 11131940299825), (11362632097386, 11362632097389), (11594730585690, 11594730585693),
  (11828224348120, 11828224348123), (12063102218483, 12063102218486), (12299353272145, 12299353272148), (12536966817608, 12536966817611),
  (12775932388473, 12775932388476), (13016239735805, 13016239735808), (13257878820831, 13257878820834), (13500839807988, 13500839807991),
  (13745113058283, 13745113058286), (13990689122948, 13990689122951), (14237558737375, 14237558737378), (14485712815324, 14485712815327),
  (14735142443371, 14735142443374), (14985838875600, 14985838875603), (15237793528514, 15237793528517), (15490997976162, 15490997976165),
  (15745443945467, 15745443945470), (16001123311737, 16001123311740), (16258028094367, 16258028094370), (16516150452704, 16516150452707),
  (16775482682082, 16775482682085), (17036017210001, 17036017210004), (17297746592466, 17297746592469), (17560663510457, 17560663510460),
  (17824760766533, 17824760766536), (18090031281565, 18090031281568), (18356468091590, 18356468091593), (18624064344776, 18624064344779),
  (18892813298502, 18892813298505), (19162708316539, 19162708316542), (19433742866335, 19433742866338), (19705910516385, 19705910516388),
  (19979204933711, 19979204933714), (20253619881407, 20253619881410), (20529149216286, 20529149216289), (20805786886596, 20805786886599),
  (21083526929815, 21083526929818), (21362363470522, 21362363470525), (21642290718334, 21642290718337), (21923302965910, 21923302965913),
  (22205394587026, 22205394587029), (22488560034703, 22488560034706), (22772793839397, 22772793839400), (23058090607252, 23058090607255),
  (23344445018396, 23344445018399), (23631851825303, 23631851825306), (23920305851190, 23920305851193), (24209801988478, 24209801988481),
  (24500335197289, 24500335197292), (24791900503988, 24791900503991), (25084492999777, 25084492999780), (25378107839321, 25378107839324),
  (25672740239415, 25672740239418), (25968385477698, 25968385477701), (26265038891391, 26265038891394), (26562695876083, 26562695876086),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span2N64 : supportGridAdverse375BLower330B0Span2N64.Valid (67/47:ℚ) (67/47:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_adv330B0Span2p126_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p126_0_0_valid : cap_adv330B0Span2p126_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p126_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p126_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p126_0_1_valid : cap_adv330B0Span2p126_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p126_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p126_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p126_0_2_valid : cap_adv330B0Span2p126_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p126_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p126_0_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p126_0_3_valid : cap_adv330B0Span2p126_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p126_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p126_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p126_0_4_valid : cap_adv330B0Span2p126_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p126_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p126_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p126_0_5_valid : cap_adv330B0Span2p126_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p126_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p126_0_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(2129951/20000000:ℚ),(154531/12500000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p126_0_6_valid : cap_adv330B0Span2p126_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p126_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p126_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(154531/12500000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p126_0_7_valid : cap_adv330B0Span2p126_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p126_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p126_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p126_0_8_valid : cap_adv330B0Span2p126_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p126_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p126_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(1245071/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p126_0_9_valid : cap_adv330B0Span2p126_0_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p126_0_9) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p126_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(5907029/100000000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p126_0_10_valid : cap_adv330B0Span2p126_0_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p126_0_10) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p126_0_11 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(2129951/20000000:ℚ),(5907029/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p126_0_11_valid : cap_adv330B0Span2p126_0_11.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p126_0_11) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p126_0_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p126_0_12_valid : cap_adv330B0Span2p126_0_12.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p126_0_12) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p126_0_13 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p126_0_13_valid : cap_adv330B0Span2p126_0_13.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p126_0_13) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p126_0_14 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p126_0_14_valid : cap_adv330B0Span2p126_0_14.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p126_0_14) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p126_0_15 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p126_0_15_valid : cap_adv330B0Span2p126_0_15.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p126_0_15) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p126_0 : ChartReplay 64 65 16 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 172923471282840329870798046374280901322063093526828700725380466216650407632716334259000606976727796015998184665599725385466827290586696884837092245443108156962341483569776559764914401151989050949971026810436110041163526816641992744815270718629753619281585990927298136738883672989217835409856843567678361978222224448738694688471578693898529954183677502478849828510279759093970965535952635612392925140962243620098508776980363789059587927313427994924549832269266279854709116416054213234459244684244344703979364417415735131650771938022570765572472909607365521236906670079208844086159295932012604451327778033124185907624890470234273390630383863991554870576489316854879880109241844323777621416783642042669489267912729644291755091591829342799670106192344852510780270001749557896100568894976727985792447028975322379481298825798804927568100129201099423852170563922493889826133044839786560725274992693128892751282139470688419848787681622772419057433999689047738560652465447265243673335210571342962745609070880518535157073327219177518519987769193845837348804135849649749319705018205617167122757878979224745842007684562176538938780133307938495075150117710036130825653593437177889344782131621744789459302717552543818159861825698656889413032901866858691018348278530767178066986304421564408563851807176842977264417422053852591493675192868146363852685980888006219130602901920601338800156995923142442074518971606157466084206133424058846756774905073717062573585611497671154333681618398143306478899369810265321643619097854519246509767009480607676824264402431343434075407745163942211194065126460514956383753711445434386942782674570299303372280442714560213949252261308997238738358040749625923575222419699 j.val
  caps := ![cap_adv330B0Span2p126_0_0,cap_adv330B0Span2p126_0_1,cap_adv330B0Span2p126_0_2,cap_adv330B0Span2p126_0_3,cap_adv330B0Span2p126_0_4,cap_adv330B0Span2p126_0_5,cap_adv330B0Span2p126_0_6,cap_adv330B0Span2p126_0_7,cap_adv330B0Span2p126_0_8,cap_adv330B0Span2p126_0_9,cap_adv330B0Span2p126_0_10,cap_adv330B0Span2p126_0_11,cap_adv330B0Span2p126_0_12,cap_adv330B0Span2p126_0_13,cap_adv330B0Span2p126_0_14,cap_adv330B0Span2p126_0_15]
  extra := asRow 0 0

private def leaf_adv330B0Span2p126_0_0 : ReplayLeaf 65 16 := (decodeReplayLeaf 16 3642014550979279983690328092535530276688151841288254682144412339730792133780580378924966516523696193743814008691204581722498596422164640188891185551387110129673895159040814912548564392791273998519565935802911347395187549757396232682940910263652482 (-1048688227347148773/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p126_0_1 : ReplayLeaf 65 16 := (decodeReplayLeaf 16 3636753331310149140018378382951551335593493126661130382904195538115333431260507666699372888693287321417464142206793874705778107832515336874430362433796207674071402930889362078882315395061201261673448336045288202130150504214894207043941185876811906 (-2094346549324512747/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p126_0_2 : ReplayLeaf 65 16 := (decodeReplayLeaf 16 3604919318764982830212664623592817488605437767322702785765576053235326529624590236759380968617723781128912776062060266100016081740110556094736103408941583533252704306825813638405756643429827636558158021893259720740164450125701771062636517726535808 (-103800693118760637/25000000000000000:ℚ) true)
private def leaf_adv330B0Span2p126_0_3 : ReplayLeaf 65 16 := (decodeReplayLeaf 16 3632214835845975793029336674075308180295195908814440218577702291809140124879924539966267473665038645084178491136263766287930087207411472590349032127391936042677382030358190823603148679863468865167800451464620966686317452207083932806143295459627264 (-2091732913743198335103/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p126_0_4 : ReplayLeaf 65 16 := (decodeReplayLeaf 16 3611123463396943879092046042789212393060275141434551954497777619787572853412042529591288432029544438724469698511404482218715546543390158405999676791081059892114741015044889419948116530616951243613625285788624813692852745694482800176570786406805634 (-2079586781622394997643/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p126_0_5 : ReplayLeaf 65 16 := (decodeReplayLeaf 16 3576677490620078554212200367642333277542094706444248278318555761112136775738277745584285028646529269851684876017977281674112650843365723987811439179386959829633854434363906651728346155909011539158577247309333662510206261211494675921001795492323458 (-164779989815073/40000000000000:ℚ) true)
private def leaf_adv330B0Span2p126_0_6 : ReplayLeaf 65 16 := (decodeReplayLeaf 16 3544660237912664794687569252438587120585938536156865116855738452489782762957171624968252253996293619210642749449669874686019499037377044973512396644120506577869649767011652090872596717602584767792291137585931017132971292310177307089002715544383618 (-255163956587561289/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p126_0_7 : ReplayLeaf 65 16 := (decodeReplayLeaf 16 3622645636055372131548678813997449955749850415360306152740970427003431274518437805291506443835667959474256832119164553075448806118328663275216207739476779862816332500081976461062602577844802355331500366136110359390137604472136144690007298334437506 (-32597221773621038193/7812500000000000000:ℚ) true)
private def leaf_adv330B0Span2p126_0_8 : ReplayLeaf 65 16 := (decodeReplayLeaf 16 3420358134298958313475485421044306685186465817082804323887422218166108979866787355780382548482745781610791860075126955238340321955791473958510171436346103059978414726790490289384413534796659883795477884274808382208602159945600958704125211874832512 (-1969728109800308133/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p126_0_9 : ReplayLeaf 65 16 := (decodeReplayLeaf 16 3051061797912233791027046315060485462655098407849714586001321404667156905020669207907069649745192093442146501588476296291129572906487452046524812460882174055387620608776205367843774071232770626810390549507335740395152876044855470384149889108480130 (-1757056458049504887/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p126_0_10 : ReplayLeaf 65 16 := (decodeReplayLeaf 16 3514307879012029487935882892147097532814139581618776478601630607870744632810946139294217027290173408269030171381231057951599963830309643895467270615781197610640908046349496948085502608517001142343191688101451177708674366614157108443047067423748226 (-2054790276407950359/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p126_0_11 : ReplayLeaf 65 16 := (decodeReplayLeaf 16 3633193445104795496230799007698126697990488475088033804427281206243432925332594010682584221783149577215640011076837077440773497743988286534125191805991816605418419140366178539838800207208065937093842115605379831059516695645105099908313676598919298 (-2092296473190281817/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p126_0_12 : ReplayLeaf 65 16 := (decodeReplayLeaf 16 3634816116835808959672161223627375129426899670930235327122011237943428870628194788696210842176723057126883727950879732352295247250089237242618273583407549893453195250195163838408434770477602677277561499621833448831851216637090482661358299637391490 (-523307746834992027/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p126_0_13 : ReplayLeaf 65 16 := (decodeReplayLeaf 16 3538643188388794635602838295039728135095986995501990766893061248882214012277821832992303210227676803784760487549553637810940049304248181115448576247330759485863873333184623262409546472076444293802052729891663419904845222139384207602866581654466690 (-2037846549452398383/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p126_0 : ChartTree 65 16 :=
  .split 2 true
    (.split 1 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.split 2 true
                  (.split 1 true
                    (.split 2 false
                      (.split 1 true
                        (.split 2 true
                          (.split 1 false
                            (.leaf leaf_adv330B0Span2p126_0_0)
                            (.leaf leaf_adv330B0Span2p126_0_1))
                          (.leaf leaf_adv330B0Span2p126_0_2))
                        (.leaf leaf_adv330B0Span2p126_0_3))
                      (.leaf leaf_adv330B0Span2p126_0_4))
                    (.leaf leaf_adv330B0Span2p126_0_5))
                  (.leaf leaf_adv330B0Span2p126_0_6))
                (.leaf leaf_adv330B0Span2p126_0_7))
              (.leaf leaf_adv330B0Span2p126_0_8))
            (.leaf leaf_adv330B0Span2p126_0_9))
          (.leaf leaf_adv330B0Span2p126_0_10))
        (.leaf leaf_adv330B0Span2p126_0_11))
      (.leaf leaf_adv330B0Span2p126_0_12))
    (.leaf leaf_adv330B0Span2p126_0_13)

private theorem support_adv330B0Span2p126_0 : ∀ j, ((model_adv330B0Span2p126_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p126_0_0_valid : leaf_adv330B0Span2p126_0_0.Valid model_adv330B0Span2p126_0 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p126_0) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_adv330B0Span2p126_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p126_0_1_valid : leaf_adv330B0Span2p126_0_1.Valid model_adv330B0Span2p126_0 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p126_0) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B0Span2p126_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p126_0_2_valid : leaf_adv330B0Span2p126_0_2.Valid model_adv330B0Span2p126_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p126_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p126_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p126_0_3_valid : leaf_adv330B0Span2p126_0_3.Valid model_adv330B0Span2p126_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p126_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p126_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p126_0_4_valid : leaf_adv330B0Span2p126_0_4.Valid model_adv330B0Span2p126_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p126_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv330B0Span2p126_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p126_0_5_valid : leaf_adv330B0Span2p126_0_5.Valid model_adv330B0Span2p126_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p126_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span2p126_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p126_0_6_valid : leaf_adv330B0Span2p126_0_6.Valid model_adv330B0Span2p126_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p126_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_adv330B0Span2p126_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p126_0_7_valid : leaf_adv330B0Span2p126_0_7.Valid model_adv330B0Span2p126_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p126_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span2p126_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p126_0_8_valid : leaf_adv330B0Span2p126_0_8.Valid model_adv330B0Span2p126_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p126_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p126_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p126_0_9_valid : leaf_adv330B0Span2p126_0_9.Valid model_adv330B0Span2p126_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p126_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv330B0Span2p126_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p126_0_10_valid : leaf_adv330B0Span2p126_0_10.Valid model_adv330B0Span2p126_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p126_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B0Span2p126_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p126_0_11_valid : leaf_adv330B0Span2p126_0_11.Valid model_adv330B0Span2p126_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p126_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p126_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p126_0_12_valid : leaf_adv330B0Span2p126_0_12.Valid model_adv330B0Span2p126_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p126_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span2p126_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p126_0_13_valid : leaf_adv330B0Span2p126_0_13.Valid model_adv330B0Span2p126_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p126_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B0Span2p126_0_13 (by decide +kernel)

private theorem valid_adv330B0Span2p126_0 : tree_adv330B0Span2p126_0.Valid model_adv330B0Span2p126_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p126_0_0_valid,leaf_adv330B0Span2p126_0_1_valid⟩,leaf_adv330B0Span2p126_0_2_valid⟩,leaf_adv330B0Span2p126_0_3_valid⟩,leaf_adv330B0Span2p126_0_4_valid⟩,leaf_adv330B0Span2p126_0_5_valid⟩,leaf_adv330B0Span2p126_0_6_valid⟩,leaf_adv330B0Span2p126_0_7_valid⟩,leaf_adv330B0Span2p126_0_8_valid⟩,leaf_adv330B0Span2p126_0_9_valid⟩,leaf_adv330B0Span2p126_0_10_valid⟩,leaf_adv330B0Span2p126_0_11_valid⟩,leaf_adv330B0Span2p126_0_12_valid⟩,leaf_adv330B0Span2p126_0_13_valid⟩

theorem middlePrimal_replay_adv330B0Span2p126_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p126_0.orders model_adv330B0Span2p126_0.signs := by
    simpa only [model_adv330B0Span2p126_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p126_0.orders model_adv330B0Span2p126_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p126_0.orders model_adv330B0Span2p126_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p126_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p126_0_0_valid
    · exact cap_adv330B0Span2p126_0_1_valid
    · exact cap_adv330B0Span2p126_0_2_valid
    · exact cap_adv330B0Span2p126_0_3_valid
    · exact cap_adv330B0Span2p126_0_4_valid
    · exact cap_adv330B0Span2p126_0_5_valid
    · exact cap_adv330B0Span2p126_0_6_valid
    · exact cap_adv330B0Span2p126_0_7_valid
    · exact cap_adv330B0Span2p126_0_8_valid
    · exact cap_adv330B0Span2p126_0_9_valid
    · exact cap_adv330B0Span2p126_0_10_valid
    · exact cap_adv330B0Span2p126_0_11_valid
    · exact cap_adv330B0Span2p126_0_12_valid
    · exact cap_adv330B0Span2p126_0_13_valid
    · exact cap_adv330B0Span2p126_0_14_valid
    · exact cap_adv330B0Span2p126_0_15_valid
  have hExtra : model_adv330B0Span2p126_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p126_0.extra.bound := by
    simp only [model_adv330B0Span2p126_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p126_0.signs i (model_adv330B0Span2p126_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p126_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p126_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p126_0 valid_adv330B0Span2p126_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p126_0 p ha hb X h

#print axioms solution
