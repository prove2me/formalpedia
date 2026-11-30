-- Prove2me | solution 1 for Hlawka330.advB0Span5p9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:13:04.902248+00:00
-- url     : https://prove2.me/submissions/c0a785e8-1141-4ec1-8c94-c117dc22b25b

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
private def cap_adv330B0Span5p9_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p9_0_0_valid : cap_adv330B0Span5p9_0_0.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p9_0_0) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p9_0_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9769490883947/10000000000000:ℚ),(10414113/100000000:ℚ),(1185547/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p9_0_1_valid : cap_adv330B0Span5p9_0_1.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p9_0_1) (p:=(133/40:ℚ)) (caps:=![⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p9_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000023509/10000000000000:ℚ),(580393/10000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p9_0_2_valid : cap_adv330B0Span5p9_0_2.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p9_0_2) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p9_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9769490883947/10000000000000:ℚ),(5765699/100000000:ℚ),(10414113/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p9_0_3_valid : cap_adv330B0Span5p9_0_3.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p9_0_3) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p9_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23178621/100000000:ℚ),(23178621/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p9_0_4_valid : cap_adv330B0Span5p9_0_4.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p9_0_4) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p9_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000023509/10000000000000:ℚ),(580393/10000000:ℚ),(580393/10000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p9_0_5_valid : cap_adv330B0Span5p9_0_5.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p9_0_5) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p9_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4131265491347/5000000000000:ℚ),(1089299/20000000:ℚ),(40553311/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p9_0_6_valid : cap_adv330B0Span5p9_0_6.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p9_0_6) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p9_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4131265491347/5000000000000:ℚ),(40553311/100000000:ℚ),(1089299/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p9_0_7_valid : cap_adv330B0Span5p9_0_7.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p9_0_7) (p:=(133/40:ℚ)) (caps:=![⟨(498936491473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p9_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000023509/10000000000000:ℚ),(580393/10000000:ℚ),(23178621/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p9_0_8_valid : cap_adv330B0Span5p9_0_8.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p9_0_8) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p9_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4131265504297/5000000000000:ℚ),(690427/3125000:ℚ),(40553311/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p9_0_9_valid : cap_adv330B0Span5p9_0_9.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p9_0_9) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p9_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3344218941347/5000000000000:ℚ),(19370417/50000000:ℚ),(19370417/50000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p9_0_10_valid : cap_adv330B0Span5p9_0_10.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p9_0_10) (p:=(133/40:ℚ)) (caps:=![⟨(498936491473/5000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span5p9_0 : ChartReplay 128 70 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span5N128 (by decide) (67/47:ℚ) 49587376355459798574133907329106519276275746527838473509258434267151227288245777317354347746956205792915938436394036683454669491791961937054435891550864817660237384905171230143266047200034890408007674561790644087106187240794797486036833735444873299393410569326357651143152663030095370015556869326312342017928082608578168425795736429743598878117164347863790346165676113907811966328780423233920789849433177647545833829389502867181496706524842211654751294150721519666403201634347107478097406082753735318947299379214132697973591737304237565667136492728355195099549005523739589560501517992375168866197280441160765771575346798087625530554845999155322603953130012006202559882230933071909453568741978578809741873355668322187680452021763958660247207441815506797359107822521171901546679315230649113467118351768430239434411187463291273950981309449387011691047786374718395529191930233536310608085333889603459896781881058125132120325259823106763293546868916866563235474841854466476121158888745627611434251969078078440529375059742413880252956874602249695431311144282335039864858883601510644025912849963852583527938958931629015338909839885327607610406885541953858833714884360906112512759069525057542813646768552108130056942543793424187852694538159957527983619654382415445883464920359493504047120140241490895585330557109749750427696622740394677351250770174138913782169577047736198760380916321158382456704888147425490879798209648371336715184463361932410464475628177131242578109961740333839147494462827416105986515322327339879922536972389651096295947984367103120870563321212833715010612238703423290690922924057247584640042425556421299891467677141365287563660024268484973912768065699521442273976435917819581253355910153548856130450461332646993201108584148635941124362565011072143671890729089769002396463551815368087975853352130036 j.val
  caps := ![cap_adv330B0Span5p9_0_0,cap_adv330B0Span5p9_0_1,cap_adv330B0Span5p9_0_2,cap_adv330B0Span5p9_0_3,cap_adv330B0Span5p9_0_4,cap_adv330B0Span5p9_0_5,cap_adv330B0Span5p9_0_6,cap_adv330B0Span5p9_0_7,cap_adv330B0Span5p9_0_8,cap_adv330B0Span5p9_0_9,cap_adv330B0Span5p9_0_10]
  extra := asRow 0 0

private def leaf_adv330B0Span5p9_0_0 : ReplayLeaf 70 11 := (decodeReplayLeaf 16 3686086557951016816191973373748043456350942537821486237410701732612331593731191733352585712954306575109625847077685093208374025906772431789612295210269115366392054544835655755707484617780423905764062561861803256337768332655508370692439824764055682 (-310559312278601351531949/73150000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p9_0_1 : ReplayLeaf 70 11 := (decodeReplayLeaf 16 3672728050583477267302374459319603696209826630334342754357277320583977987337764351034042312709153804590324536841917246540722247686211838661018198968519268250080156451009903157260505456340266687493726232952137119969869180307620066166579047207702658 (-618867673982940308316309/146300000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p9_0_2 : ReplayLeaf 70 11 := (decodeReplayLeaf 16 3681607006692552861080219612469893805062387366378506344302061409142469482946184351619153400761543552975739918572609101967098468984735097952154236422319180603031903734940238344747122410916022054347416738616963141723327411747615625275492644665536640 (-620363817883461730072683/146300000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p9_0_3 : ReplayLeaf 70 11 := (decodeReplayLeaf 16 3558190602933439397318115018378285163946736504098633649652832110303730397768558126717396900499823033675172943624114198481412115052164154825018027217852870844144233314102730344184571399034832005158173277568271014964140455104282135374604186225643650 (-2997838505720762739627957/731500000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p9_0_4 : ReplayLeaf 70 11 := (decodeReplayLeaf 16 3554974093424446968515850532670459792478108242106257107910096805776314047676554576328477242931939684852830753511468851612734528682962040065492213338363046402089893507010939996293989769083947758387381738159275506547783778134160142612679018280075394 (-149756428294891978591569/36575000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p9_0_5 : ReplayLeaf 70 11 := (decodeReplayLeaf 16 3370341253850202062125668514124473257689471769277595295767074463924183539230323660919436884583755092260502148946892824745470698724150059425550947491819319454026699828818242136230412605120369585796217636754283725029396204225153486489915990787219586 (-567914429018269681511313/146300000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p9_0_6 : ReplayLeaf 70 11 := (decodeReplayLeaf 16 3672428068074791671863679280750265635734869328664223799385103466408742980190736565421746236001230920333075486840055121506556412679616812973459659866931566989246257487946765133007152395355714070865185831204954903625739164425851038098887862946803841 (-2417254378332840579693/571484375000000000000:ℚ) true)
private def leaf_adv330B0Span5p9_0_7 : ReplayLeaf 70 11 := (decodeReplayLeaf 16 3637735326670047236091292839260451713434860233243212268488172557875657288137595532248990581308249402164561897650544207460980139433195818502320080928582274614984988640151778499173749696735575740329845183918539292945274886522927158501610318517899393 (-612971281699898654234829/146300000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p9_0_8 : ReplayLeaf 70 11 := (decodeReplayLeaf 16 3641016927460553976108675344463934111660232250961982286291079464468423542172109521036017340422565635998342366046096740093413158330204514147705815310297680620571101041563408042374511464393949335069108099074509941162710220396549216864996009377468680 (-4793158087091139243567/1142968750000000000000:ℚ) true)
private def leaf_adv330B0Span5p9_0_9 : ReplayLeaf 70 11 := (decodeReplayLeaf 16 3579816067710386425254505778116815398490687932367267497588089977639102375450877377765378795637716707274285630779263087053771872227427430949114913981988140544075577504786674050910286243142727660685314581056371405572252116292658336104170248693993601 (-60321167930036588637/14630000000000000000:ℚ) true)
private def leaf_adv330B0Span5p9_0_10 : ReplayLeaf 70 11 := (decodeReplayLeaf 16 3451729318920461354245786410162299115463235667451540175981253558985118230881024310216825595970111989994459393552137470902443029289118109873710181460319302137188843827850438138688472608998025653660815868280247195256553130418342699471412237966708999 (-310590829531836319711389/73150000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p9_0_11 : ReplayLeaf 70 11 := (decodeReplayLeaf 16 3009155541190750920484900794948432546585709373507667201915537802276753762389564881873401315184958273422279956501915762762743950654295657134909459427849344306043992541971673256066750070889469726421778248211372894255438028468469165125648290099171591 (-601957389814188046935861/146300000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p9_0_12 : ReplayLeaf 70 11 := (decodeReplayLeaf 16 3000621993438684705286600227774994436079432935822282232028426748582386670645922122944659652054594547973039968780796237183950265531538680738395590277150859543354848430951153050716500621645651596004722859124107746227851889069315168394664019217289482 (-17191049385951920180853/4180000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p9_0_13 : ReplayLeaf 70 11 := (decodeReplayLeaf 16 2287986858975181547964792510094171128531986085756791767653981543123671963153410546204269970199886745574846746731002865850176852942209494868370740305990541492429953685428921505851305894460584285487400662210339558318760935324189380586973476175417610 (-595765980505301933734299/146300000000000000000000:ℚ) true)

private def tree_adv330B0Span5p9_0 : ChartTree 70 11 :=
  .split 1 false
    (.split 0 true
      (.split 0 false
        (.split 1 true
          (.split 1 true
            (.split 0 true
              (.split 0 false
                (.split 1 false
                  (.leaf leaf_adv330B0Span5p9_0_0)
                  (.leaf leaf_adv330B0Span5p9_0_1))
                (.leaf leaf_adv330B0Span5p9_0_2))
              (.leaf leaf_adv330B0Span5p9_0_3))
            (.leaf leaf_adv330B0Span5p9_0_4))
          (.leaf leaf_adv330B0Span5p9_0_5))
        (.leaf leaf_adv330B0Span5p9_0_6))
      (.leaf leaf_adv330B0Span5p9_0_7))
    (.split 0 false
      (.split 1 true
        (.leaf leaf_adv330B0Span5p9_0_8)
        (.leaf leaf_adv330B0Span5p9_0_9))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv330B0Span5p9_0_10)
          (.leaf leaf_adv330B0Span5p9_0_11))
        (.split 1 true
          (.leaf leaf_adv330B0Span5p9_0_12)
          (.leaf leaf_adv330B0Span5p9_0_13))))

private theorem support_adv330B0Span5p9_0 : ∀ j, ((model_adv330B0Span5p9_0.support j).witness).Valid supportGridAdverse375BLower330B0Span5N128 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span5p9_0_0_valid : leaf_adv330B0Span5p9_0_0.Valid model_adv330B0Span5p9_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p9_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span5p9_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span5p9_0_1_valid : leaf_adv330B0Span5p9_0_1.Valid model_adv330B0Span5p9_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p9_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span5p9_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span5p9_0_2_valid : leaf_adv330B0Span5p9_0_2.Valid model_adv330B0Span5p9_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p9_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span5p9_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span5p9_0_3_valid : leaf_adv330B0Span5p9_0_3.Valid model_adv330B0Span5p9_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p9_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span5p9_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span5p9_0_4_valid : leaf_adv330B0Span5p9_0_4.Valid model_adv330B0Span5p9_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p9_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true true) leaf_adv330B0Span5p9_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span5p9_0_5_valid : leaf_adv330B0Span5p9_0_5.Valid model_adv330B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span5p9_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span5p9_0_6_valid : leaf_adv330B0Span5p9_0_6.Valid model_adv330B0Span5p9_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p9_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span5p9_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span5p9_0_7_valid : leaf_adv330B0Span5p9_0_7.Valid model_adv330B0Span5p9_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p9_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span5p9_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span5p9_0_8_valid : leaf_adv330B0Span5p9_0_8.Valid model_adv330B0Span5p9_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p9_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_adv330B0Span5p9_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span5p9_0_9_valid : leaf_adv330B0Span5p9_0_9.Valid model_adv330B0Span5p9_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p9_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span5p9_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span5p9_0_10_valid : leaf_adv330B0Span5p9_0_10.Valid model_adv330B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_adv330B0Span5p9_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span5p9_0_11_valid : leaf_adv330B0Span5p9_0_11.Valid model_adv330B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span5p9_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span5p9_0_12_valid : leaf_adv330B0Span5p9_0_12.Valid model_adv330B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv330B0Span5p9_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span5p9_0_13_valid : leaf_adv330B0Span5p9_0_13.Valid model_adv330B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv330B0Span5p9_0_13 (by decide +kernel)

private theorem valid_adv330B0Span5p9_0 : tree_adv330B0Span5p9_0.Valid model_adv330B0Span5p9_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span5p9_0_0_valid,leaf_adv330B0Span5p9_0_1_valid⟩,leaf_adv330B0Span5p9_0_2_valid⟩,leaf_adv330B0Span5p9_0_3_valid⟩,leaf_adv330B0Span5p9_0_4_valid⟩,leaf_adv330B0Span5p9_0_5_valid⟩,leaf_adv330B0Span5p9_0_6_valid⟩,leaf_adv330B0Span5p9_0_7_valid⟩,⟨⟨leaf_adv330B0Span5p9_0_8_valid,leaf_adv330B0Span5p9_0_9_valid⟩,⟨⟨leaf_adv330B0Span5p9_0_10_valid,leaf_adv330B0Span5p9_0_11_valid⟩,⟨leaf_adv330B0Span5p9_0_12_valid,leaf_adv330B0Span5p9_0_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span5p9_0 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span5p9_0.orders model_adv330B0Span5p9_0.signs := by
    simpa only [model_adv330B0Span5p9_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span5p9_0.orders model_adv330B0Span5p9_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span5p9_0.orders model_adv330B0Span5p9_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span5p9_0.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span5p9_0_0_valid
    · exact cap_adv330B0Span5p9_0_1_valid
    · exact cap_adv330B0Span5p9_0_2_valid
    · exact cap_adv330B0Span5p9_0_3_valid
    · exact cap_adv330B0Span5p9_0_4_valid
    · exact cap_adv330B0Span5p9_0_5_valid
    · exact cap_adv330B0Span5p9_0_6_valid
    · exact cap_adv330B0Span5p9_0_7_valid
    · exact cap_adv330B0Span5p9_0_8_valid
    · exact cap_adv330B0Span5p9_0_9_valid
    · exact cap_adv330B0Span5p9_0_10_valid
  have hExtra : model_adv330B0Span5p9_0.extra.eval (chartPoint p X)≤model_adv330B0Span5p9_0.extra.bound := by
    simp only [model_adv330B0Span5p9_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span5p9_0.signs i (model_adv330B0Span5p9_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span5p9_0 p (133/40 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span5N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span5N128,support_adv330B0Span5p9_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span5p9_0 valid_adv330B0Span5p9_0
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span5p9_0 p ha hb X h

#print axioms solution
