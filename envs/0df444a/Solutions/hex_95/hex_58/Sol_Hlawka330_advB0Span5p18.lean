-- Prove2me | solution 1 for Hlawka330.advB0Span5p18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:41:21.578883+00:00
-- url     : https://prove2.me/submissions/9b8fe9dd-67db-40fa-98ed-d33872baf9b3

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span5N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111554527227, 10111554527230), (10223477649556, 10223477649559), (10335767735467, 10335767735470),
  (10448423173084, 10448423173087), (10561442369790, 10561442369793), (10674823751849, 10674823751852), (10788565764050, 10788565764053),
  (10902666869347, 10902666869350), (11017125548516, 11017125548519), (11131940299822, 11131940299825), (11247109638690, 11247109638693),
  (11362632097386, 11362632097389), (11478506224710, 11478506224713), (11594730585690, 11594730585693), (11711303761289, 11711303761292),
  (11828224348120, 11828224348123), (11945490958160, 11945490958163), (12063102218483, 12063102218486), (12181056770988, 12181056770991),
  (12299353272145, 12299353272148), (12417990392736, 12417990392739), (12536966817608, 12536966817611), (12656281245433, 12656281245436),
  (12775932388473, 12775932388476), (12895918972347, 12895918972350), (13016239735805, 13016239735808), (13136893430512, 13136893430515),
  (13257878820831, 13257878820834), (13379194683611, 13379194683614), (13500839807988, 13500839807991), (13622812995178, 13622812995181),
  (13745113058283, 13745113058286), (13867738822104, 13867738822107), (13990689122948, 13990689122951), (14113962808445, 14113962808448),
  (14237558737375, 14237558737378), (14361475779485, 14361475779488), (14485712815324, 14485712815327), (14610268736070, 14610268736073),
  (14735142443371, 14735142443374), (14860332849180, 14860332849183), (14985838875600, 14985838875603), (15111659454730, 15111659454733),
  (15237793528514, 15237793528517), (15364240048593, 15364240048596), (15490997976162, 15490997976165), (15618066281827, 15618066281830),
  (15745443945467, 15745443945470), (15873129956097, 15873129956100), (16001123311737, 16001123311740), (16129423019281, 16129423019284),
  (16258028094367, 16258028094370), (16386937561256, 16386937561259), (16516150452704, 16516150452707), (16645665809848, 16645665809851),
  (16775482682082, 16775482682085), (16905600126943, 16905600126946), (17036017210001, 17036017210004), (17166733004743, 17166733004746),
  (17297746592466, 17297746592469), (17429057062172, 17429057062175), (17560663510457, 17560663510460), (17692565041416, 17692565041419),
  (17824760766533, 17824760766536), (17957249804591, 17957249804594), (18090031281565, 18090031281568), (18223104330536, 18223104330539),
  (18356468091590, 18356468091593), (18490121711728, 18490121711731), (18624064344776, 18624064344779), (18758295151297, 18758295151300),
  (18892813298502, 18892813298505), (19027617960165, 19027617960168), (19162708316539, 19162708316542), (19298083554274, 19298083554277),
  (19433742866335, 19433742866338), (19569685451919, 19569685451922), (19705910516385, 19705910516388), (19842417271169, 19842417271172),
  (19979204933711, 19979204933714), (20116272727381, 20116272727384), (20253619881407, 20253619881410), (20391245630800, 20391245630803),
  (20529149216286, 20529149216289), (20667329884236, 20667329884239), (20805786886596, 20805786886599), (20944519480822, 20944519480825),
  (21083526929815, 21083526929818), (21222808501851, 21222808501854), (21362363470522, 21362363470525), (21502191114672, 21502191114675),
  (21642290718334, 21642290718337), (21782661570669, 21782661570672), (21923302965910, 21923302965913), (22064214203298, 22064214203301),
  (22205394587026, 22205394587029), (22346843426185, 22346843426188), (22488560034703, 22488560034706), (22630543731293, 22630543731296),
  (22772793839397, 22772793839400), (22915309687136, 22915309687139), (23058090607252, 23058090607255), (23201135937060, 23201135937063),
  (23344445018396, 23344445018399), (23488017197568, 23488017197571), (23631851825303, 23631851825306), (23775948256702, 23775948256705),
  (23920305851190, 23920305851193), (24064923972471, 24064923972474), (24209801988478, 24209801988481), (24354939271331, 24354939271334),
  (24500335197289, 24500335197292), (24645989146705, 24645989146708), (24791900503988, 24791900503991), (24938068657551, 24938068657554),
  (25084492999777, 25084492999780), (25231172926971, 25231172926974), (25378107839321, 25378107839324), (25525297140858, 25525297140861),
  (25672740239415, 25672740239418), (25820436546589, 25820436546592), (25968385477698, 25968385477701), (26116586451748, 26116586451751),
  (26265038891391, 26265038891394), (26413742222891, 26413742222894), (26562695876083, 26562695876086), (26711899284341, 26711899284344),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span5N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B0Span5N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span5N128 : supportGridAdverse375BLower330B0Span5N128.Valid (67/47:ℚ) (67/47:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (133/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1158931039239/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1597519321507/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6158931039239/5000000000000 : ℝ) ^ (133/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6158931039239/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(133/40:ℚ)) ⟨6158931039239, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2783076279997/2000000000000 : ℝ) ^ (133/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2783076279997/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(133/40:ℚ)) ⟨2783076279997, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (133/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(176732719/146300000:ℚ),(645793089/292600000:ℚ),(22401/31250:ℚ),(1158931039239/5000000000000:ℚ),(1597519321507/10000000000000:ℚ)⟩
private def cap_adv330B0Span5p18_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p18_0_0_valid : cap_adv330B0Span5p18_0_0.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p18_0_0) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p18_0_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9769490883947/10000000000000:ℚ),(10414113/100000000:ℚ),(1185547/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p18_0_1_valid : cap_adv330B0Span5p18_0_1.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p18_0_1) (p:=(133/40:ℚ)) (caps:=![⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p18_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9769490883947/10000000000000:ℚ),(5765699/100000000:ℚ),(10414113/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p18_0_2_valid : cap_adv330B0Span5p18_0_2.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p18_0_2) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p18_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000023509/10000000000000:ℚ),(580393/10000000:ℚ),(580393/10000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p18_0_3_valid : cap_adv330B0Span5p18_0_3.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p18_0_3) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p18_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000023509/10000000000000:ℚ),(580393/10000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p18_0_4_valid : cap_adv330B0Span5p18_0_4.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p18_0_4) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p18_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9769490883947/10000000000000:ℚ),(1185547/100000000:ℚ),(10414113/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p18_0_5_valid : cap_adv330B0Span5p18_0_5.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p18_0_5) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p18_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000023509/10000000000000:ℚ),(298437/25000000:ℚ),(580393/10000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p18_0_6_valid : cap_adv330B0Span5p18_0_6.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p18_0_6) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p18_0_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9769490883947/10000000000000:ℚ),(10414113/100000000:ℚ),(5765699/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p18_0_7_valid : cap_adv330B0Span5p18_0_7.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p18_0_7) (p:=(133/40:ℚ)) (caps:=![⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p18_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4131265491347/5000000000000:ℚ),(40553311/100000000:ℚ),(1089299/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p18_0_8_valid : cap_adv330B0Span5p18_0_8.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p18_0_8) (p:=(133/40:ℚ)) (caps:=![⟨(498936491473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p18_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4131265504297/5000000000000:ℚ),(690427/3125000:ℚ),(40553311/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p18_0_9_valid : cap_adv330B0Span5p18_0_9.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p18_0_9) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p18_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000023509/10000000000000:ℚ),(23178621/100000000:ℚ),(580393/10000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p18_0_10_valid : cap_adv330B0Span5p18_0_10.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p18_0_10) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p18_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4131265491347/5000000000000:ℚ),(1089299/20000000:ℚ),(40553311/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p18_0_11_valid : cap_adv330B0Span5p18_0_11.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p18_0_11) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p18_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000023509/10000000000000:ℚ),(580393/10000000:ℚ),(23178621/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p18_0_12_valid : cap_adv330B0Span5p18_0_12.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p18_0_12) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p18_0_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4131265504297/5000000000000:ℚ),(40553311/100000000:ℚ),(690427/3125000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p18_0_13_valid : cap_adv330B0Span5p18_0_13.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p18_0_13) (p:=(133/40:ℚ)) (caps:=![⟨(498936491473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span5p18_0 : ChartReplay 128 67 14 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span5N128 (by decide) (67/47:ℚ) 399587816412110898675131859437245559656952191628063783384770797132871527305456924915124056795044488615200453575862601455967392889046951035243503036051283963618855795009558318215156964899382071261928361809292119934771676799167897948035404761768639353867337648686004118867844446818780972002289413686643349065517300635402030967063148508012308563145786362414118582707578942614090745292818053108741098340384743000232421905825601766572449943073505726605077756346615354043729277146522460671893781209368242872241053543758921541003916553709775351432883340221385348912603230031321018103863793241863075442753397726378172710597457612506492941487340691012488918896459667582155523294817730356284926737242832172067463095850437291481571171650293673322004362810465888860729627448760500398341378683689572945734825533728550639610265686416572042239709499411553720389906627513745772157329927000453848379934602684262476447837644218038148514678881187772030792512744777877805451375493393223796198079301861991444028082167833790310341107406914572788326845703120775138032694446151041070504966830179688073247500213182021591307728219551607410805085336267595748020977048258217427996983947408012901332021313337629893622346106373767935635237613758169704512992731693520562873016457858046044969029717314914665354477467171235605926505880869801501278508535450734859701889825223216912012373112530898183145414238351241016970598380103441161018706726278112150896323480591361885540991071502021928230215439652003183907565514955216806620491662692276082109627687758306536571831756435347408584093535833548674450450294267537840260033528565079010622717973991059573414641312736543629843248044416978507982814494005050950866814505335579719473309501485901837660769024116887273020158356 j.val
  caps := ![cap_adv330B0Span5p18_0_0,cap_adv330B0Span5p18_0_1,cap_adv330B0Span5p18_0_2,cap_adv330B0Span5p18_0_3,cap_adv330B0Span5p18_0_4,cap_adv330B0Span5p18_0_5,cap_adv330B0Span5p18_0_6,cap_adv330B0Span5p18_0_7,cap_adv330B0Span5p18_0_8,cap_adv330B0Span5p18_0_9,cap_adv330B0Span5p18_0_10,cap_adv330B0Span5p18_0_11,cap_adv330B0Span5p18_0_12,cap_adv330B0Span5p18_0_13]
  extra := asRow 0 0

private def leaf_adv330B0Span5p18_0_0 : ReplayLeaf 67 14 := (decodeReplayLeaf 16 3686618227914313352640378830632361479840910526252170134828009485975994668450986749840221138661436879649026545517605702373257893807496620543025407100378194607713780196878073064969573986918950340049385569643984471114289145707657262796545909510246530 (-621208208015768269412589/146300000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p18_0_1 : ReplayLeaf 67 14 := (decodeReplayLeaf 16 3646439950667407696721091277534117321348256160978433745206250749813720019920358889757611167074369886279835846108698528428660203818891706959486203208175903838235812853713098922674776457936045615627892852624137763838991726774311010561787518018932864 (-307219013147892956162589/73150000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p18_0_2 : ReplayLeaf 67 14 := (decodeReplayLeaf 16 3578187691701400530017310503538434664696062510259339232155057495210156517215170910178877705509916521228847237984155348398010062177030999431455180673321891703474829214623629772985751293747215324967355388687132677777716467180396809391943282058788994 (-3014686512716048346233037/731500000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p18_0_3 : ReplayLeaf 67 14 := (decodeReplayLeaf 16 3671781348815597012887300186938396367454914744817165899412889100872029849970936678761010204358692952057314435381399805555638695401891903332493031963251075662118367382945573513682133799951050987687141872473709602209671090169040432582758057461903488 (-77338518405774825243159/18287500000000000000000:ℚ) true)
private def leaf_adv330B0Span5p18_0_4 : ReplayLeaf 67 14 := (decodeReplayLeaf 16 3649971549905284352239078758215988247079475247947944924342608863539871744663412769785386616447986832973824874314608411973945445532817488652718001059785957581050444568932266933571825297577294696807641009141284135807101333056929411270086167638315136 (-38439570851084507914983/9143750000000000000000:ℚ) true)
private def leaf_adv330B0Span5p18_0_5 : ReplayLeaf 67 14 := (decodeReplayLeaf 16 3587369860138652770540105524120479428468727941669227699885650484421977644971328623304023113826848316261061936426491996323128681563773546776547567442842833763666451552202371969801458916860375790901177098076944171214641383142030726512285516035833986 (-302242262159524307767683/73150000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p18_0_6 : ReplayLeaf 67 14 := (decodeReplayLeaf 16 3669245732139768307082189561249016292418438222276341964242264142187601084025146467545110163258568072719498345109345209895063596005313539302612547695312769564461905907862942168887452959895192986380058813094463945875239721423990419683826115040948354 (-38642555265622171015017/9143750000000000000000:ℚ) true)
private def leaf_adv330B0Span5p18_0_7 : ReplayLeaf 67 14 := (decodeReplayLeaf 16 3606316762680367217907498578310492305407226504947849009496795200457716292005820774129601711297023530342231772528653121503123434769867564316985400630982099470085867534818504813849339539051263340548115885449333856590125296368698202062146964301496450 (-607677131371803210712683/146300000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p18_0_8 : ReplayLeaf 67 14 := (decodeReplayLeaf 16 3521059582235427696271484589584045795433295098572179965864208240429823946715207055826767155926372144666671918086608268931210268800401885571462628083915009875214354001069710578139891837965311934477079525033580635955318567591576764236282109308391554 (-59331101009827898313/14630000000000000000:ℚ) true)
private def leaf_adv330B0Span5p18_0_9 : ReplayLeaf 67 14 := (decodeReplayLeaf 16 3644090986301837561475386561633304767112757689070847492469988180607119810626471478132905234115990814321870972232430233443031900979481097053180665868865361385919852526767139656540686637468718085213967308433236419618759220130050672586543190954872962 (-61404223007046063591/14630000000000000000:ℚ) true)
private def leaf_adv330B0Span5p18_0_10 : ReplayLeaf 67 14 := (decodeReplayLeaf 16 3603975351924896826599724527182697061713657322943010810893651063791708377722845672402072522626264418595905891388589693582941783531281227431791723859462299039841066019402228533738045258934644750438071541796942301289157185111510487564262014511853698 (-303641297618672299831389/73150000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p18_0_11 : ReplayLeaf 67 14 := (decodeReplayLeaf 16 3571179374110061870645245001678312858890024414400358356298997199060557209609380805722567052513682097034288153670484428977881886775819174871969800628703479495736084193826268376349841394721974881237769815010108601093035174566373679434084250381484162 (-300878186787124273334313/73150000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p18_0_12 : ReplayLeaf 67 14 := (decodeReplayLeaf 16 3673372217243397368712725911076159576776380993278075729054618466794695932319644060510502775747038353970279561811374096749208169141078848422591532797442936095870437171739763573340846224662102395889704450556727041679094595454636602044974976648458370 (-3868601346891832449/914375000000000000:ℚ) true)
private def leaf_adv330B0Span5p18_0_13 : ReplayLeaf 67 14 := (decodeReplayLeaf 16 3617805282703454221325780991784954644972236881783274103395996923499075326703474190553917360319382655589056765588696975656877792251607702028183781245549456786477324786537450908479570451951851500776228655547600451617910855042208450307399327104417920 (-609612987779776472122473/146300000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p18_0_14 : ReplayLeaf 67 14 := (decodeReplayLeaf 16 3505162488841883379706430490904536950466738025452894613726518195888655877268321441175800080918646145958602732930255886437360661558514232207963153048539733809906851795896669882264303287676108908663765972075821866180827173506335824981909796688019586 (-18457258574233493832327/4571875000000000000000:ℚ) true)

private def tree_adv330B0Span5p18_0 : ChartTree 67 14 :=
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
                      (.split 0 true
                        (.split 0 false
                          (.leaf leaf_adv330B0Span5p18_0_0)
                          (.leaf leaf_adv330B0Span5p18_0_1))
                        (.leaf leaf_adv330B0Span5p18_0_2))
                      (.leaf leaf_adv330B0Span5p18_0_3))
                    (.leaf leaf_adv330B0Span5p18_0_4))
                  (.leaf leaf_adv330B0Span5p18_0_5))
                (.leaf leaf_adv330B0Span5p18_0_6))
              (.leaf leaf_adv330B0Span5p18_0_7))
            (.leaf leaf_adv330B0Span5p18_0_8))
          (.leaf leaf_adv330B0Span5p18_0_9))
        (.leaf leaf_adv330B0Span5p18_0_10))
      (.leaf leaf_adv330B0Span5p18_0_11))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv330B0Span5p18_0_12)
        (.leaf leaf_adv330B0Span5p18_0_13))
      (.leaf leaf_adv330B0Span5p18_0_14))

private theorem support_adv330B0Span5p18_0 : ∀ j, ((model_adv330B0Span5p18_0.support j).witness).Valid supportGridAdverse375BLower330B0Span5N128 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span5p18_0_0_valid : leaf_adv330B0Span5p18_0_0.Valid model_adv330B0Span5p18_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p18_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span5p18_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span5p18_0_1_valid : leaf_adv330B0Span5p18_0_1.Valid model_adv330B0Span5p18_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p18_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span5p18_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span5p18_0_2_valid : leaf_adv330B0Span5p18_0_2.Valid model_adv330B0Span5p18_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p18_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span5p18_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span5p18_0_3_valid : leaf_adv330B0Span5p18_0_3.Valid model_adv330B0Span5p18_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p18_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B0Span5p18_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span5p18_0_4_valid : leaf_adv330B0Span5p18_0_4.Valid model_adv330B0Span5p18_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p18_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span5p18_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span5p18_0_5_valid : leaf_adv330B0Span5p18_0_5.Valid model_adv330B0Span5p18_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p18_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span5p18_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span5p18_0_6_valid : leaf_adv330B0Span5p18_0_6.Valid model_adv330B0Span5p18_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p18_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv330B0Span5p18_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span5p18_0_7_valid : leaf_adv330B0Span5p18_0_7.Valid model_adv330B0Span5p18_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p18_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span5p18_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span5p18_0_8_valid : leaf_adv330B0Span5p18_0_8.Valid model_adv330B0Span5p18_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p18_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span5p18_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span5p18_0_9_valid : leaf_adv330B0Span5p18_0_9.Valid model_adv330B0Span5p18_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p18_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B0Span5p18_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span5p18_0_10_valid : leaf_adv330B0Span5p18_0_10.Valid model_adv330B0Span5p18_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p18_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span5p18_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span5p18_0_11_valid : leaf_adv330B0Span5p18_0_11.Valid model_adv330B0Span5p18_0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p18_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span5p18_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span5p18_0_12_valid : leaf_adv330B0Span5p18_0_12.Valid model_adv330B0Span5p18_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p18_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span5p18_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span5p18_0_13_valid : leaf_adv330B0Span5p18_0_13.Valid model_adv330B0Span5p18_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p18_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span5p18_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span5p18_0_14_valid : leaf_adv330B0Span5p18_0_14.Valid model_adv330B0Span5p18_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p18_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) leaf_adv330B0Span5p18_0_14 (by decide +kernel)

private theorem valid_adv330B0Span5p18_0 : tree_adv330B0Span5p18_0.Valid model_adv330B0Span5p18_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span5p18_0_0_valid,leaf_adv330B0Span5p18_0_1_valid⟩,leaf_adv330B0Span5p18_0_2_valid⟩,leaf_adv330B0Span5p18_0_3_valid⟩,leaf_adv330B0Span5p18_0_4_valid⟩,leaf_adv330B0Span5p18_0_5_valid⟩,leaf_adv330B0Span5p18_0_6_valid⟩,leaf_adv330B0Span5p18_0_7_valid⟩,leaf_adv330B0Span5p18_0_8_valid⟩,leaf_adv330B0Span5p18_0_9_valid⟩,leaf_adv330B0Span5p18_0_10_valid⟩,leaf_adv330B0Span5p18_0_11_valid⟩,⟨⟨leaf_adv330B0Span5p18_0_12_valid,leaf_adv330B0Span5p18_0_13_valid⟩,leaf_adv330B0Span5p18_0_14_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span5p18_0 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span5p18_0.orders model_adv330B0Span5p18_0.signs := by
    simpa only [model_adv330B0Span5p18_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span5p18_0.orders model_adv330B0Span5p18_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span5p18_0.orders model_adv330B0Span5p18_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span5p18_0.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span5p18_0_0_valid
    · exact cap_adv330B0Span5p18_0_1_valid
    · exact cap_adv330B0Span5p18_0_2_valid
    · exact cap_adv330B0Span5p18_0_3_valid
    · exact cap_adv330B0Span5p18_0_4_valid
    · exact cap_adv330B0Span5p18_0_5_valid
    · exact cap_adv330B0Span5p18_0_6_valid
    · exact cap_adv330B0Span5p18_0_7_valid
    · exact cap_adv330B0Span5p18_0_8_valid
    · exact cap_adv330B0Span5p18_0_9_valid
    · exact cap_adv330B0Span5p18_0_10_valid
    · exact cap_adv330B0Span5p18_0_11_valid
    · exact cap_adv330B0Span5p18_0_12_valid
    · exact cap_adv330B0Span5p18_0_13_valid
  have hExtra : model_adv330B0Span5p18_0.extra.eval (chartPoint p X)≤model_adv330B0Span5p18_0.extra.bound := by
    simp only [model_adv330B0Span5p18_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span5p18_0.signs i (model_adv330B0Span5p18_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span5p18_0 p (133/40 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span5N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span5N128,support_adv330B0Span5p18_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span5p18_0 valid_adv330B0Span5p18_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (133/40 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]]]
    OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span5p18_0 p ha hb X h

#print axioms solution
