-- Prove2me | solution 1 for Hlawka330.advB0Span2p111
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:34:25.015256+00:00
-- url     : https://prove2.me/submissions/168d1cdb-4bc1-4da9-875a-71f0997f1a5a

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
private def cap_adv330B0Span2p111_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_0_0_valid : cap_adv330B0Span2p111_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_0_1_valid : cap_adv330B0Span2p111_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(1245071/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_0_2_valid : cap_adv330B0Span2p111_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(2129951/20000000:ℚ),(154531/12500000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_0_3_valid : cap_adv330B0Span2p111_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_0_4_valid : cap_adv330B0Span2p111_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_0_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(2129951/20000000:ℚ),(5907029/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_0_5_valid : cap_adv330B0Span2p111_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(5907029/100000000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_0_6_valid : cap_adv330B0Span2p111_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_0_7_valid : cap_adv330B0Span2p111_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_0_8_valid : cap_adv330B0Span2p111_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_0_9_valid : cap_adv330B0Span2p111_0_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_0_9) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_0_10_valid : cap_adv330B0Span2p111_0_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_0_10) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_0_11_valid : cap_adv330B0Span2p111_0_11.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_0_11) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_0_12_valid : cap_adv330B0Span2p111_0_12.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_0_12) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_0_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_0_13_valid : cap_adv330B0Span2p111_0_13.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_0_13) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p111_0 : ChartReplay 64 52 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 24122370522159106640822443023036176615853667068037113260332140391435482998623264490159977142196523329775599973191548061120936994856143008344670283462752568861283301253545610366678433295724637120350338173827338062600622354663813296974633447090406195439690621080073592813549335543825975248028695367255490122977422890103596278705068314245737580051221824124269468775063399492806039299066978478874550614339993693534354032714048161124119747570570380406741764983407944955302258944560433644502448539190347046238854951038064293817313990488133905904688286962791669925975314023815257139121941665129948418432007782784668785838317225264293991781491761292984799848247149190287441686642103098339980227796658020108238400028628809139063402646673657622673871358018287836696368161251247708417960763881445637100449155924682350908652009090142965638430791998669948393898813312062429696338261616814602335216380217810148161569150841200723650481187901619521441814603803573477969980102036951461157147896896547400466449027882184821198918951890731469624188441788171600127876607763401721170808310576193114125261374051370474735041740013317120436355393630035576444406011950108886170957335479856510873266828078019742248174754992990708659606775223259790966024849408753113583582860309332632111591774407715696310885248916045184541387187812692720930288759716921611636146028268151692 j.val
  caps := ![cap_adv330B0Span2p111_0_0,cap_adv330B0Span2p111_0_1,cap_adv330B0Span2p111_0_2,cap_adv330B0Span2p111_0_3,cap_adv330B0Span2p111_0_4,cap_adv330B0Span2p111_0_5,cap_adv330B0Span2p111_0_6,cap_adv330B0Span2p111_0_7,cap_adv330B0Span2p111_0_8,cap_adv330B0Span2p111_0_9,cap_adv330B0Span2p111_0_10,cap_adv330B0Span2p111_0_11,cap_adv330B0Span2p111_0_12,cap_adv330B0Span2p111_0_13]
  extra := asRow 0 0

private def leaf_adv330B0Span2p111_0_0 : ReplayLeaf 52 14 := (decodeReplayLeaf 16 3637914946308833042050097831739825611354859418348328179908977113462644506086963422754231896896153646588866326181610839838179611396683559962161218287214332763838215725416318048138113522311026213585181486011793117590244019049694512425026299174584448 (-52375387446663471/12500000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_0_1 : ReplayLeaf 52 14 := (decodeReplayLeaf 16 3608313520439837867613969943758222598246058234931541471671162591885049624922946189898308434326935887417159849412383925265586054118493238636860199433434540119129983720491216039759539230543727635774312586999658718607382464832614851779718067394465920 (-2077968544459570730979/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_0_2 : ReplayLeaf 52 14 := (decodeReplayLeaf 16 3576740836757191485010595045123394190461480313100599436464389206464435603780822971082778887603049718494168905615351376404533646601122577654575391035985066186320830769638492227078768954746597368547042121701757989612550240328335928470765648032694400 (-41195727821202519/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_0_3 : ReplayLeaf 52 14 := (decodeReplayLeaf 16 3552491586441700095218671575165930546200275072191115439493897533883894206263599737625447761264908118177591077147824586675628062139654047169723108302570347532690259627510307704982677118323222278973985439142392822947408427984031000481992299081883778 (-1022910811078599721221/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_0_4 : ReplayLeaf 52 14 := (decodeReplayLeaf 16 3309269196175700047716829830617542119665242945714123928744008399741179944948976036082558685404597425912722039188414192158512684441084149427830329200478005718236435370555842526944504219771574613784639519386442079094528637767541332496812911912366208 (-9528769108026069/2500000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_0_5 : ReplayLeaf 52 14 := (decodeReplayLeaf 16 3100524165238875457360776051180298972037700497500066180263001673706381440729436415242501192066314190944999363394334372561547076559957298879867072172634574406457179403771249024354300324206126631758301756878659689846667930938887477154465030008721538 (-892770507253219869/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_0_6 : ReplayLeaf 52 14 := (decodeReplayLeaf 16 3444693547863449832973856496027994152089805309063085473090226166668422481530342060282965996563937876252547337406158671398917725117957388789526759657717185697060528387112021036830519620783970149612623783724813115301907101054135812244804749863665929 (-39674849756840013/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_0_7 : ReplayLeaf 52 14 := (decodeReplayLeaf 16 3576803792190333147312038630546720113902091569357835529581114104024768788977521262899076284184495685386889937035248157483846886113914060220938840180441516644307722057694927605113160062861181865267001580227643191307696798974281624695770626744602889 (-102991131453415109271/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_0_8 : ReplayLeaf 52 14 := (decodeReplayLeaf 16 3613937782238520846063981053186609175726291681953507344286731968465627394515361092136703066762645876990705171802793794331200905144204498063355936216474336514886922753439709596593167275742134031036561280174094437613635824402964329817931690291748994 (-2081207483943297291/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_0_9 : ReplayLeaf 52 14 := (decodeReplayLeaf 16 3641838030925328316571384980285142056175949110488395856310155865187746132553837073136637693118507964135620610916990745239284105565466957623834496023057416196864166883071659577691175184965721293404886085843196792112965316959128796667418096501248128 (-2097274766417549487/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p111_0 : ChartTree 52 14 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_adv330B0Span2p111_0_0)
                    (.leaf leaf_adv330B0Span2p111_0_1))
                  (.leaf leaf_adv330B0Span2p111_0_2))
                (.leaf leaf_adv330B0Span2p111_0_3))
              (.leaf leaf_adv330B0Span2p111_0_4))
            (.leaf leaf_adv330B0Span2p111_0_5))
          (.leaf leaf_adv330B0Span2p111_0_6))
        (.leaf leaf_adv330B0Span2p111_0_7))
      (.leaf leaf_adv330B0Span2p111_0_8))
    (.leaf leaf_adv330B0Span2p111_0_9)

private theorem support_adv330B0Span2p111_0 : ∀ j, ((model_adv330B0Span2p111_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p111_0_0_valid : leaf_adv330B0Span2p111_0_0.Valid model_adv330B0Span2p111_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv330B0Span2p111_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_0_1_valid : leaf_adv330B0Span2p111_0_1.Valid model_adv330B0Span2p111_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B0Span2p111_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_0_2_valid : leaf_adv330B0Span2p111_0_2.Valid model_adv330B0Span2p111_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv330B0Span2p111_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_0_3_valid : leaf_adv330B0Span2p111_0_3.Valid model_adv330B0Span2p111_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p111_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_0_4_valid : leaf_adv330B0Span2p111_0_4.Valid model_adv330B0Span2p111_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p111_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_0_5_valid : leaf_adv330B0Span2p111_0_5.Valid model_adv330B0Span2p111_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv330B0Span2p111_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_0_6_valid : leaf_adv330B0Span2p111_0_6.Valid model_adv330B0Span2p111_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv330B0Span2p111_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_0_7_valid : leaf_adv330B0Span2p111_0_7.Valid model_adv330B0Span2p111_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B0Span2p111_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_0_8_valid : leaf_adv330B0Span2p111_0_8.Valid model_adv330B0Span2p111_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv330B0Span2p111_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_0_9_valid : leaf_adv330B0Span2p111_0_9.Valid model_adv330B0Span2p111_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p111_0_9 (by decide +kernel)

private theorem valid_adv330B0Span2p111_0 : tree_adv330B0Span2p111_0.Valid model_adv330B0Span2p111_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p111_0_0_valid,leaf_adv330B0Span2p111_0_1_valid⟩,leaf_adv330B0Span2p111_0_2_valid⟩,leaf_adv330B0Span2p111_0_3_valid⟩,leaf_adv330B0Span2p111_0_4_valid⟩,leaf_adv330B0Span2p111_0_5_valid⟩,leaf_adv330B0Span2p111_0_6_valid⟩,leaf_adv330B0Span2p111_0_7_valid⟩,leaf_adv330B0Span2p111_0_8_valid⟩,leaf_adv330B0Span2p111_0_9_valid⟩

theorem middlePrimal_replay_adv330B0Span2p111_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p111_0.orders model_adv330B0Span2p111_0.signs := by
    simpa only [model_adv330B0Span2p111_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p111_0.orders model_adv330B0Span2p111_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p111_0.orders model_adv330B0Span2p111_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p111_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p111_0_0_valid
    · exact cap_adv330B0Span2p111_0_1_valid
    · exact cap_adv330B0Span2p111_0_2_valid
    · exact cap_adv330B0Span2p111_0_3_valid
    · exact cap_adv330B0Span2p111_0_4_valid
    · exact cap_adv330B0Span2p111_0_5_valid
    · exact cap_adv330B0Span2p111_0_6_valid
    · exact cap_adv330B0Span2p111_0_7_valid
    · exact cap_adv330B0Span2p111_0_8_valid
    · exact cap_adv330B0Span2p111_0_9_valid
    · exact cap_adv330B0Span2p111_0_10_valid
    · exact cap_adv330B0Span2p111_0_11_valid
    · exact cap_adv330B0Span2p111_0_12_valid
    · exact cap_adv330B0Span2p111_0_13_valid
  have hExtra : model_adv330B0Span2p111_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p111_0.extra.bound := by
    simp only [model_adv330B0Span2p111_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p111_0.signs i (model_adv330B0Span2p111_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p111_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p111_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p111_0 valid_adv330B0Span2p111_0
private def model_adv330B0Span2p111_1 : ChartReplay 64 22 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 67091048687237539819339534682071466317415151479137063680272049054939191491981857897733315073184394684351710417231543203745229424676889229078999203415941343767916398743231118249095302568978698414422354705855169655511682507515751145285034970879128962955430120927958887884589053547850018934476172458014549199413934341650662218323671214478064458303065752401253381652166393865083112997125460444822382680036532491358200422546262786161507644826891121533741194604717869947929443687572575371644574762816342423343272445880763388211437291881368528701372886320157435656109417699187 j.val
  caps := ![cap_adv330B0Span2p111_0_0,cap_adv330B0Span2p111_0_9,cap_adv330B0Span2p111_0_7,cap_adv330B0Span2p111_0_8]
  extra := asRow 0 0

private def leaf_adv330B0Span2p111_1_0 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 3641528098488856048912297638445997918172226164239739115476786816673637282114822796542109356953147308678675442459317513259839521605066844318897737269827978493425628948584131561693821278007347363981752984590024140640495194857297996306292225343152256 (-2097096306221149317/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_1_1 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 3285589331780140802320096459319908109126359784556895529065413338247478206953315483270092336568959902996289414860299404310119321040746252102389859602568258847770396203990034672392878487835090089083688927875821312454942780132783164273937878826344576 (-378423402016089711/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_1_2 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 3158421023837551373575281628548270977603344024950721267831718010550199008030296420524287685427567572056236560477998243920856571016273507119240695562113002538794123259858998172803448442402868512878021794045674399020514078306657168659587298786054274 (-1818882862049405517/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_1_3 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 3543539803112490324562946403256547920886957392243443973363036341326779023756223274308450761961129680603351830898167342352895971201530436637574662265945150322845374759979762991361205755253352182021944380705863864909242038282792103673601853743886466 (-1020333199219150869/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_1_4 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 3420016606934724730419249406924926609816579256550067651688984467622668899416450146627737682327069572950763128842050674226440442595010799245384676921765239739873284212285556783420330401278519283854641874045300605141352253551688404477372391018479744 (-19695314685405621/5000000000000000:ℚ) true)

private def tree_adv330B0Span2p111_1 : ChartTree 22 4 :=
  .split 1 true
    (.split 1 false
      (.split 0 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p111_1_0)
          (.leaf leaf_adv330B0Span2p111_1_1))
        (.leaf leaf_adv330B0Span2p111_1_2))
      (.leaf leaf_adv330B0Span2p111_1_3))
    (.leaf leaf_adv330B0Span2p111_1_4)

private theorem support_adv330B0Span2p111_1 : ∀ j, ((model_adv330B0Span2p111_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p111_1_0_valid : leaf_adv330B0Span2p111_1_0.Valid model_adv330B0Span2p111_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p111_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_1_1_valid : leaf_adv330B0Span2p111_1_1.Valid model_adv330B0Span2p111_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p111_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_1_2_valid : leaf_adv330B0Span2p111_1_2.Valid model_adv330B0Span2p111_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p111_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_1_3_valid : leaf_adv330B0Span2p111_1_3.Valid model_adv330B0Span2p111_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p111_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_1_4_valid : leaf_adv330B0Span2p111_1_4.Valid model_adv330B0Span2p111_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p111_1_4 (by decide +kernel)

private theorem valid_adv330B0Span2p111_1 : tree_adv330B0Span2p111_1.Valid model_adv330B0Span2p111_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p111_1_0_valid,leaf_adv330B0Span2p111_1_1_valid⟩,leaf_adv330B0Span2p111_1_2_valid⟩,leaf_adv330B0Span2p111_1_3_valid⟩,leaf_adv330B0Span2p111_1_4_valid⟩

theorem middlePrimal_replay_adv330B0Span2p111_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p111_1.orders model_adv330B0Span2p111_1.signs := by
    simpa only [model_adv330B0Span2p111_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p111_1.orders model_adv330B0Span2p111_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p111_1.orders model_adv330B0Span2p111_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p111_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p111_0_0_valid
    · exact cap_adv330B0Span2p111_0_9_valid
    · exact cap_adv330B0Span2p111_0_7_valid
    · exact cap_adv330B0Span2p111_0_8_valid
  have hExtra : model_adv330B0Span2p111_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p111_1.extra.bound := by
    simp only [model_adv330B0Span2p111_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p111_1.signs i (model_adv330B0Span2p111_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p111_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p111_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p111_1 valid_adv330B0Span2p111_1
private def cap_adv330B0Span2p111_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_2_1_valid : cap_adv330B0Span2p111_2_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_2_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_2_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_2_2_valid : cap_adv330B0Span2p111_2_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_2_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_2_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(253457/100000000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_2_3_valid : cap_adv330B0Span2p111_2_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_2_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_2_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_2_4_valid : cap_adv330B0Span2p111_2_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_2_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_2_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(126821/50000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_2_5_valid : cap_adv330B0Span2p111_2_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_2_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_2_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(2236501/100000000:ℚ),(155521/12500000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_2_7_valid : cap_adv330B0Span2p111_2_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_2_7) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p111_2_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(154531/12500000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p111_2_10_valid : cap_adv330B0Span2p111_2_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p111_2_10) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p111_2 : ChartReplay 64 64 20 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 4090218070400363258641610668577500689322598694977574591903171632004936766393620146292909834479452311865024343420951523306794829130394411027765004549692734790998619131192390537544700888647721159042735934865640891179491006259419909411920018946906447457740864842812320415268746030361911520496626246562357972822742443340215875405138812793077299725116365333559993872206334958581549428039657930707087670051057195353150924203439362135307622500737730234923981758128027647498791484553480860660927090310464442177316463946193101487582737578541260677572850427348909205413045966350017501395625803407442546925888742888966646360244396110251320806897504123381353049981726599438919729048860621612743522591936992341142963919408261930508725501004173460676845402154017544415125012558292457672172901651304295330506249576428207853681064795369285482323819256421345756594216663686422955887427767200995190272671164121818129205395797230873836701416557786927506146036272835187634977794950009233982162961735407336273992955043848841802395588708584321207335952215782073944093745113890378941365958944000465246838093445864990283343974334350759471322321546731048674047240076504043631447987825322921227110252790969060516096231320667223439012085882059567442779010733434397255510395740734335466600604518643580197867152747817205940612197429990958791424030661954534414348811726198587045464346629620388498840015931640382214493659636859076404929989530728121294254745037359822716169404542597826900081532387765430297871138871896358813468634925262373525584469445937203931417117470214518622469549592077744099563642224022260547559687392102526387101364297739052171829065225626085135099157882759362268833 j.val
  caps := ![cap_adv330B0Span2p111_0_0,cap_adv330B0Span2p111_2_1,cap_adv330B0Span2p111_2_2,cap_adv330B0Span2p111_2_3,cap_adv330B0Span2p111_2_4,cap_adv330B0Span2p111_2_5,cap_adv330B0Span2p111_0_1,cap_adv330B0Span2p111_2_7,cap_adv330B0Span2p111_0_3,cap_adv330B0Span2p111_0_4,cap_adv330B0Span2p111_2_10,cap_adv330B0Span2p111_0_6,cap_adv330B0Span2p111_0_2,cap_adv330B0Span2p111_0_5,cap_adv330B0Span2p111_0_7,cap_adv330B0Span2p111_0_8,cap_adv330B0Span2p111_0_10,cap_adv330B0Span2p111_0_11,cap_adv330B0Span2p111_0_9,cap_adv330B0Span2p111_0_13]
  extra := asRow 0 0

private def leaf_adv330B0Span2p111_2_0 : ReplayLeaf 64 20 := (decodeReplayLeaf 16 3641959904517248022997463595427775651782930999755872239995285409861371686373092184402585133688660595694902473687812368524998985720747367078189464088979160199028610558501843617541948107388802187298547044969402500826253960073192328599082367620800642 (-262168119468344441637/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_2_1 : ReplayLeaf 64 20 := (decodeReplayLeaf 16 3629711621552783125640111683147034278176675623757453402660170012236224449672315600026245958513193890824037509144041318080231915979830873974317388301933194150638747803096149554294754354150380553362296844040778348641674169235945159723310579750379650 (-65321604982387586679/15625000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_2_2 : ReplayLeaf 64 20 := (decodeReplayLeaf 16 3604167942935509164437942424130723869360439067064828303553994576113922790489392407944043059127637593455903003637636491898174884601551757102128255328675224638264553381909375008304039614302124031255292265772711011186047867607645857761461137459675266 (-2075581170731656754427/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_2_3 : ReplayLeaf 64 20 := (decodeReplayLeaf 16 3637477175533155771603548352332651644935140497561568022656886963552749215738144761760189640546107685537594415847221432727021227683700667803127079006663485121675790672644455238606666598634764741195938468160733195886493541229922708274566595941036162 (-1047381704124025701/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_2_4 : ReplayLeaf 64 20 := (decodeReplayLeaf 16 3609016396883085025433683212028089793911435853281725632156697280858865248467420577745639435838577582510928100119567256544009661211600282994584661334380518620640276055560853181427541408420613136615844154550598540860172764749420690104940029721325698 (-207837332025630537/50000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_2_5 : ReplayLeaf 64 20 := (decodeReplayLeaf 16 3579106028361010014503396257663476025848487822677518988629671354749455605314655806544485178777918652637067295859108424150156115911693986286786989576304301502905579538817838144811658321586520727559384564671385653273610371630055069480291975979790466 (-1030574225473523037/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_2_6 : ReplayLeaf 64 20 := (decodeReplayLeaf 16 3539756850986811156793917546535046819739712204663087658796948680214619959553061773855330652590173101338607270256977796149963809250251718255541482810721113762788755550767302248579551645367511771955579542200536847719429163919109173863731325644976258 (-1019243947500156519/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_2_7 : ReplayLeaf 64 20 := (decodeReplayLeaf 16 3618222111746303079115411757099690682115393591203040984389080787048193632590339401899775389737250838997815437073013733675319517763845637517872414133023698921906901467965252926127958374451932173027722464418030577444327185990811433963369941377978624 (-2083674764225001994089/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_2_8 : ReplayLeaf 64 20 := (decodeReplayLeaf 16 3255324855225975788793387430347580886188799211186050271518079124320666788772860616676476968067750342630134558801376824340454671288208693614065870117315129553492195557871178521082451148183239485167663786645300606080706136639422245703933275051126912 (-937344083652198519/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_2_9 : ReplayLeaf 64 20 := (decodeReplayLeaf 16 3111254615371124687614053597306655584131764205176701578132545507912944793070291011086192230337856962259480981711849097836622029962492275935513599731766466278564560454351033570673834523093533178917982581458720811882588966618389154772113273067778178 (-4479301172732457/1250000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_2_10 : ReplayLeaf 64 20 := (decodeReplayLeaf 16 3442685355501103703413364171470852927036344965813722938058636136227206827742473194922995090775438153606496306618283823428683463555361984748128836998419881479878338079398900245368726830445420260693947560116585412986404656422264268584352780828799110 (-396517199314161051/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_2_11 : ReplayLeaf 64 20 := (decodeReplayLeaf 16 3587592300932624082511736975206335888928312576312727421412810459033956828242057790086663418184050852540241469506645409245728035688702772059638564087029477485167863707901170207941493746702781155534280782663465793427737038971333080480107284676915334 (-516508882020938397/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_2_12 : ReplayLeaf 64 20 := (decodeReplayLeaf 16 3514843560202758345216859990733957832039885062551185436243711550469290507272211251791340677467067431932289867102562896364919944092581294779521346255010748055296151860153957912611194149076117469804086570139008974067554435122166121623404131094106242 (-80965628970801297/20000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_2_13 : ReplayLeaf 64 20 := (decodeReplayLeaf 16 3633817503533691022689726378145879923787508795052568875393565100172986449849733444714478908384087900262244726966427748015735066926172203827150675852963827915643942294626671025185834865361018204493541182849497349104220447876830240981797828960047238 (-1046327941809361023/250000000000000000:ℚ) true)

private def tree_adv330B0Span2p111_2 : ChartTree 64 20 :=
  .split 2 false
    (.split 1 true
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 2 true
                    (.split 1 false
                      (.split 2 false
                        (.split 1 true
                          (.split 2 true
                            (.leaf leaf_adv330B0Span2p111_2_0)
                            (.leaf leaf_adv330B0Span2p111_2_1))
                          (.leaf leaf_adv330B0Span2p111_2_2))
                        (.leaf leaf_adv330B0Span2p111_2_3))
                      (.leaf leaf_adv330B0Span2p111_2_4))
                    (.leaf leaf_adv330B0Span2p111_2_5))
                  (.leaf leaf_adv330B0Span2p111_2_6))
                (.leaf leaf_adv330B0Span2p111_2_7))
              (.leaf leaf_adv330B0Span2p111_2_8))
            (.leaf leaf_adv330B0Span2p111_2_9))
          (.leaf leaf_adv330B0Span2p111_2_10))
        (.leaf leaf_adv330B0Span2p111_2_11))
      (.leaf leaf_adv330B0Span2p111_2_12))
    (.leaf leaf_adv330B0Span2p111_2_13)

private theorem support_adv330B0Span2p111_2 : ∀ j, ((model_adv330B0Span2p111_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p111_2_0_valid : leaf_adv330B0Span2p111_2_0.Valid model_adv330B0Span2p111_2 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_2) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv330B0Span2p111_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_2_1_valid : leaf_adv330B0Span2p111_2_1.Valid model_adv330B0Span2p111_2 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_2) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p111_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_2_2_valid : leaf_adv330B0Span2p111_2_2.Valid model_adv330B0Span2p111_2 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_2) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p111_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_2_3_valid : leaf_adv330B0Span2p111_2_3.Valid model_adv330B0Span2p111_2 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_2) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B0Span2p111_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_2_4_valid : leaf_adv330B0Span2p111_2_4.Valid model_adv330B0Span2p111_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B0Span2p111_2_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_2_5_valid : leaf_adv330B0Span2p111_2_5.Valid model_adv330B0Span2p111_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p111_2_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_2_6_valid : leaf_adv330B0Span2p111_2_6.Valid model_adv330B0Span2p111_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p111_2_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_2_7_valid : leaf_adv330B0Span2p111_2_7.Valid model_adv330B0Span2p111_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv330B0Span2p111_2_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_2_8_valid : leaf_adv330B0Span2p111_2_8.Valid model_adv330B0Span2p111_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p111_2_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_2_9_valid : leaf_adv330B0Span2p111_2_9.Valid model_adv330B0Span2p111_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv330B0Span2p111_2_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_2_10_valid : leaf_adv330B0Span2p111_2_10.Valid model_adv330B0Span2p111_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv330B0Span2p111_2_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_2_11_valid : leaf_adv330B0Span2p111_2_11.Valid model_adv330B0Span2p111_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p111_2_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_2_12_valid : leaf_adv330B0Span2p111_2_12.Valid model_adv330B0Span2p111_2 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p111_2_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_2_13_valid : leaf_adv330B0Span2p111_2_13.Valid model_adv330B0Span2p111_2 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_2) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv330B0Span2p111_2_13 (by decide +kernel)

private theorem valid_adv330B0Span2p111_2 : tree_adv330B0Span2p111_2.Valid model_adv330B0Span2p111_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p111_2_0_valid,leaf_adv330B0Span2p111_2_1_valid⟩,leaf_adv330B0Span2p111_2_2_valid⟩,leaf_adv330B0Span2p111_2_3_valid⟩,leaf_adv330B0Span2p111_2_4_valid⟩,leaf_adv330B0Span2p111_2_5_valid⟩,leaf_adv330B0Span2p111_2_6_valid⟩,leaf_adv330B0Span2p111_2_7_valid⟩,leaf_adv330B0Span2p111_2_8_valid⟩,leaf_adv330B0Span2p111_2_9_valid⟩,leaf_adv330B0Span2p111_2_10_valid⟩,leaf_adv330B0Span2p111_2_11_valid⟩,leaf_adv330B0Span2p111_2_12_valid⟩,leaf_adv330B0Span2p111_2_13_valid⟩

theorem middlePrimal_replay_adv330B0Span2p111_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p111_2.orders model_adv330B0Span2p111_2.signs := by
    simpa only [model_adv330B0Span2p111_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p111_2.orders model_adv330B0Span2p111_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p111_2.orders model_adv330B0Span2p111_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p111_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p111_0_0_valid
    · exact cap_adv330B0Span2p111_2_1_valid
    · exact cap_adv330B0Span2p111_2_2_valid
    · exact cap_adv330B0Span2p111_2_3_valid
    · exact cap_adv330B0Span2p111_2_4_valid
    · exact cap_adv330B0Span2p111_2_5_valid
    · exact cap_adv330B0Span2p111_0_1_valid
    · exact cap_adv330B0Span2p111_2_7_valid
    · exact cap_adv330B0Span2p111_0_3_valid
    · exact cap_adv330B0Span2p111_0_4_valid
    · exact cap_adv330B0Span2p111_2_10_valid
    · exact cap_adv330B0Span2p111_0_6_valid
    · exact cap_adv330B0Span2p111_0_2_valid
    · exact cap_adv330B0Span2p111_0_5_valid
    · exact cap_adv330B0Span2p111_0_7_valid
    · exact cap_adv330B0Span2p111_0_8_valid
    · exact cap_adv330B0Span2p111_0_10_valid
    · exact cap_adv330B0Span2p111_0_11_valid
    · exact cap_adv330B0Span2p111_0_9_valid
    · exact cap_adv330B0Span2p111_0_13_valid
  have hExtra : model_adv330B0Span2p111_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p111_2.extra.bound := by
    simp only [model_adv330B0Span2p111_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p111_2.signs i (model_adv330B0Span2p111_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p111_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p111_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p111_2 valid_adv330B0Span2p111_2
private def model_adv330B0Span2p111_3 : ChartReplay 64 42 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 5471878667446332151383262498370316133081596578093678927062130544540952376578968199001460364783534376720830391777790157575509284045715326047602852584322434407690913520645219005421683565800381013132843368800633782579684542167274778803356501513883694469959878120480223281196537790037270220664210945832108305239061408725200844821374766112037498000455525792232951805633258834514021514273272397779279906409582526992204789916163653678038491434840793144862130771670546031688630963284028355875329844965042888887899169033534866919849569744017417415572071707219515574907386548212808218321563542858876903601862929976578765279642497680808629936844934057913074146985540710153928536936519788529426844694386178227720709441543778060280006959873558300675351565010571216663820129422531919238784528783145834651840511334902092758100887159724854043322704995984924091210764059775248970878011619549709945414497162005527041134267104250322490829270121317608236993915112192402244340397369792481994770539440162504086466206365349848908134999073754924219857577998959930626737042299474873683811549387705777427215675459 j.val
  caps := ![cap_adv330B0Span2p111_0_0,cap_adv330B0Span2p111_0_1,cap_adv330B0Span2p111_0_3,cap_adv330B0Span2p111_0_4,cap_adv330B0Span2p111_0_6,cap_adv330B0Span2p111_0_10,cap_adv330B0Span2p111_0_13,cap_adv330B0Span2p111_0_7,cap_adv330B0Span2p111_0_9,cap_adv330B0Span2p111_0_8]
  extra := asRow 0 0

private def leaf_adv330B0Span2p111_3_0 : ReplayLeaf 42 10 := (decodeReplayLeaf 16 3639910297534009585990666995251575105749378277077283074292134728227681296074132864740240152896513673429524249747764661013587732792536947969749663629828924661643696396536828165457159736433914798136781753188983663147208541782193262845065274660851842 (-41923292498221287/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_3_1 : ReplayLeaf 42 10 := (decodeReplayLeaf 16 3612017289894126544478835028929801524826945043299920525786125050180680315993178624626741100309373862173494629725503486164482856494444042439823999716096628832646472597018211287624498655932371562350803476795992107006427492078005889352706282370412800 (-416020303125973148223/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_3_2 : ReplayLeaf 42 10 := (decodeReplayLeaf 16 3604710213999876175301856893587289073255175594414324717844175100454756519938053875459754468548634373992483102408602372056172545377161508959042922809088937404078441940329227396226168121050789316614551159332277781075602998505811298114720699675787520 (-20758934912840099289/5000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_3_3 : ReplayLeaf 42 10 := (decodeReplayLeaf 16 3510083796056524852763716521673358667826482987581602510604599460763341724132499376683782164052041221991598029116225514554168995684545354287700612190871857774177827544058815009794554693884236412331503687894208579775273717363885374341048616227594368 (-2021399698373844741/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_3_4 : ReplayLeaf 42 10 := (decodeReplayLeaf 16 3472185927651801586414756145618316668643593021215712065479423227752977871292543263854187620104349267847629493426322334433422836879144247036077190899326883931940892477257034520977519244194542009687407480777747052156399984309159505277076983707418754 (-249946862785431189/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_3_5 : ReplayLeaf 42 10 := (decodeReplayLeaf 16 2950212872250299599452220089058173623705067920306399248760623215093617712507434989825868825692004076595445061022558971875971677211746516078280360884133864477424361636868372817554043801231888966147999403725553976366023061898870540843654380158066818 (-4247447936465859/1250000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_3_6 : ReplayLeaf 42 10 := (decodeReplayLeaf 16 3222473006743334481314235101052795632676292847645104836063004208162542089165962370883030099148196452926601173011411059204673936176473262238195709365862781059999784811518217200642755292889628838086422058646646217839496531084923097949127264024371328 (-463942331945127123/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_3_7 : ReplayLeaf 42 10 := (decodeReplayLeaf 16 3523179646168044767502518791274700000513104437878870885026228242566362079428062284148483112877829786866402289722793091472693499632847396038368511377763829986063018709424076504218970796021606227848765210296306882967548293806490757492495290485366914 (-2028941315790952251/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_3_8 : ReplayLeaf 42 10 := (decodeReplayLeaf 16 3568027669366339119130351748878519459009492747939880641407693519759744341843995919374048419304264182311066942491551387448168500207225641496608389268929469129445570993977199110092489179511218653621772023340305995856468740734636767292962102585094278 (-2054768598239588121/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_3_9 : ReplayLeaf 42 10 := (decodeReplayLeaf 16 3344639496406391679191533597472814644244474692289934032572341699475039535896043268710131791811593964550498535832863260387220002553158299551369994658893415748047485283353717173979974521561437505195529615688678179161271864452935898657881321687146626 (-481530748254987249/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p111_3_10 : ReplayLeaf 42 10 := (decodeReplayLeaf 16 3452001509353366484584574516796789307765230227891214131521878603420136111824940464746996752016969760238597135115407960236585263214539636195888287186101179296081127715542502436223322011846628016374105905283038602763703959515025443196184810552307842 (-1987951037743378767/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p111_3 : ChartTree 42 10 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 0 true
              (.split 1 true
                (.split 2 true
                  (.split 1 false
                    (.split 2 false
                      (.leaf leaf_adv330B0Span2p111_3_0)
                      (.leaf leaf_adv330B0Span2p111_3_1))
                    (.leaf leaf_adv330B0Span2p111_3_2))
                  (.leaf leaf_adv330B0Span2p111_3_3))
                (.leaf leaf_adv330B0Span2p111_3_4))
              (.leaf leaf_adv330B0Span2p111_3_5))
            (.leaf leaf_adv330B0Span2p111_3_6))
          (.leaf leaf_adv330B0Span2p111_3_7))
        (.leaf leaf_adv330B0Span2p111_3_8))
      (.leaf leaf_adv330B0Span2p111_3_9))
    (.leaf leaf_adv330B0Span2p111_3_10)

private theorem support_adv330B0Span2p111_3 : ∀ j, ((model_adv330B0Span2p111_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p111_3_0_valid : leaf_adv330B0Span2p111_3_0.Valid model_adv330B0Span2p111_3 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_3) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv330B0Span2p111_3_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_3_1_valid : leaf_adv330B0Span2p111_3_1.Valid model_adv330B0Span2p111_3 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_3) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B0Span2p111_3_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_3_2_valid : leaf_adv330B0Span2p111_3_2.Valid model_adv330B0Span2p111_3 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_3) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B0Span2p111_3_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_3_3_valid : leaf_adv330B0Span2p111_3_3.Valid model_adv330B0Span2p111_3 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_3) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p111_3_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_3_4_valid : leaf_adv330B0Span2p111_3_4.Valid model_adv330B0Span2p111_3 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p111_3_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_3_5_valid : leaf_adv330B0Span2p111_3_5.Valid model_adv330B0Span2p111_3 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p111_3_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_3_6_valid : leaf_adv330B0Span2p111_3_6.Valid model_adv330B0Span2p111_3 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p111_3_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_3_7_valid : leaf_adv330B0Span2p111_3_7.Valid model_adv330B0Span2p111_3 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B0Span2p111_3_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_3_8_valid : leaf_adv330B0Span2p111_3_8.Valid model_adv330B0Span2p111_3 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv330B0Span2p111_3_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_3_9_valid : leaf_adv330B0Span2p111_3_9.Valid model_adv330B0Span2p111_3 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_3) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span2p111_3_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p111_3_10_valid : leaf_adv330B0Span2p111_3_10.Valid model_adv330B0Span2p111_3 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p111_3) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B0Span2p111_3_10 (by decide +kernel)

private theorem valid_adv330B0Span2p111_3 : tree_adv330B0Span2p111_3.Valid model_adv330B0Span2p111_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p111_3_0_valid,leaf_adv330B0Span2p111_3_1_valid⟩,leaf_adv330B0Span2p111_3_2_valid⟩,leaf_adv330B0Span2p111_3_3_valid⟩,leaf_adv330B0Span2p111_3_4_valid⟩,leaf_adv330B0Span2p111_3_5_valid⟩,leaf_adv330B0Span2p111_3_6_valid⟩,leaf_adv330B0Span2p111_3_7_valid⟩,leaf_adv330B0Span2p111_3_8_valid⟩,leaf_adv330B0Span2p111_3_9_valid⟩,leaf_adv330B0Span2p111_3_10_valid⟩

theorem middlePrimal_replay_adv330B0Span2p111_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p111_3.orders model_adv330B0Span2p111_3.signs := by
    simpa only [model_adv330B0Span2p111_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p111_3.orders model_adv330B0Span2p111_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p111_3.orders model_adv330B0Span2p111_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p111_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p111_0_0_valid
    · exact cap_adv330B0Span2p111_0_1_valid
    · exact cap_adv330B0Span2p111_0_3_valid
    · exact cap_adv330B0Span2p111_0_4_valid
    · exact cap_adv330B0Span2p111_0_6_valid
    · exact cap_adv330B0Span2p111_0_10_valid
    · exact cap_adv330B0Span2p111_0_13_valid
    · exact cap_adv330B0Span2p111_0_7_valid
    · exact cap_adv330B0Span2p111_0_9_valid
    · exact cap_adv330B0Span2p111_0_8_valid
  have hExtra : model_adv330B0Span2p111_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p111_3.extra.bound := by
    simp only [model_adv330B0Span2p111_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p111_3.signs i (model_adv330B0Span2p111_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p111_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p111_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p111_3 valid_adv330B0Span2p111_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,true,false]],![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p111_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p111_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p111_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p111_3 p ha hb X h

#print axioms solution
