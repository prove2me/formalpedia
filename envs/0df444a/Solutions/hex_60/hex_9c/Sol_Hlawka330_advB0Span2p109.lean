-- Prove2me | solution 1 for Hlawka330.advB0Span2p109
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:33:07.303144+00:00
-- url     : https://prove2.me/submissions/c6c75d39-a5ca-4f13-bba3-915236d174df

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
private def cap_adv330B0Span2p109_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p109_0_0_valid : cap_adv330B0Span2p109_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p109_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p109_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p109_0_1_valid : cap_adv330B0Span2p109_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p109_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p109_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p109_0_2_valid : cap_adv330B0Span2p109_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p109_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p109_0_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p109_0_3_valid : cap_adv330B0Span2p109_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p109_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p109_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p109_0_4_valid : cap_adv330B0Span2p109_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p109_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p109_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p109_0_5_valid : cap_adv330B0Span2p109_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p109_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p109_0_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(2129951/20000000:ℚ),(154531/12500000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p109_0_6_valid : cap_adv330B0Span2p109_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p109_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p109_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p109_0_7_valid : cap_adv330B0Span2p109_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p109_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p109_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(5907029/100000000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p109_0_8_valid : cap_adv330B0Span2p109_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p109_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p109_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p109_0_9_valid : cap_adv330B0Span2p109_0_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p109_0_9) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p109_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p109_0_10_valid : cap_adv330B0Span2p109_0_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p109_0_10) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p109_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p109_0_11_valid : cap_adv330B0Span2p109_0_11.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p109_0_11) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p109_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p109_0_12_valid : cap_adv330B0Span2p109_0_12.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p109_0_12) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p109_0 : ChartReplay 64 60 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 112027944480374184584442080518878737574478422011816544328368912738073830882893460366010827854506749252927088665678872090555062157373239019478681945984848657216561094947166940389047015296204711945740403735616503979250662397722783804862317548940684031045015843074814783398109881412723328080767479188694456371580860476281415931411014937713316014284740686401780556028875922276632639781993992057290750502466938509575561204153301666584801773900543102699368571475968190307442171837077550795805978911281998798925824199707363064868862339481607563434973055343066806346955819824781832852878732519285619532585436139652640828155188378510490267038822401505890234281189873131400432257514727160921149518975965039715898277474632702452813928223038744174207735452537661028256114828685136461467795501959633429718043844106828762242378287549218872541185948253750100046694060055670180152676297542602976921827872146090169526535821471846956798610147109479294794665072634953049998595062994805060420226247631065087014926362296302435241395037368897767529115988067822729947881358112373810140186467509752530281451042783505727468365362813732380801044865104819990343369872054528949463374350319499789121624560899734414376592117018942831769968417767863639812768422642937071965375556947363601243781802382852493674555163298318306495382911058871927634399750941085869841345038552979154283893543209427395882540834878736825691489953838702070814300615705503229429968133080611898666550002455352480822417634174457733787822549358274498537289136651552664675096751323008369127565806899617914180567029 j.val
  caps := ![cap_adv330B0Span2p109_0_0,cap_adv330B0Span2p109_0_1,cap_adv330B0Span2p109_0_2,cap_adv330B0Span2p109_0_3,cap_adv330B0Span2p109_0_4,cap_adv330B0Span2p109_0_5,cap_adv330B0Span2p109_0_6,cap_adv330B0Span2p109_0_7,cap_adv330B0Span2p109_0_8,cap_adv330B0Span2p109_0_9,cap_adv330B0Span2p109_0_10,cap_adv330B0Span2p109_0_11,cap_adv330B0Span2p109_0_12]
  extra := asRow 0 0

private def leaf_adv330B0Span2p109_0_0 : ReplayLeaf 60 13 := (decodeReplayLeaf 16 3641994078091215991176307665082853472206442330823865263120829875660895005700671712759507049205822924194161331936375783288490284118662235738979505278135608661599449275885444814384270495808307036176123331023088752130980480723539091415917132823875712 (-1048682325294647619/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_0_1 : ReplayLeaf 60 13 := (decodeReplayLeaf 16 3637353765172285235139428494434137302516513729535151490316790045749224785978103422150650640053118981207790487583197094307023143664354918753617402094219282536743064048178965942134053177333559830891255811476810991705659446124522828369761125174251650 (-261836538048805098861/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_0_2 : ReplayLeaf 60 13 := (decodeReplayLeaf 16 3608337561757500385092597105062789978862348807830745772342266690100582207662693539082788454516177424100409383643403311031279164188194320818636764047995181758139150526509653455463513247081550168847611283745083500013961633685638389043075487603843202 (-1038991192490291007/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_0_3 : ReplayLeaf 60 13 := (decodeReplayLeaf 16 3632783778968075653467319328344933984747512934717125362549424793268350067391930887971164009755510738624568886626097434507920753497003704625862335544271069434238148266388222431932507216117546159207092429927551873805446470730509664312070627301367936 (-261507570183675003/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_0_4 : ReplayLeaf 60 13 := (decodeReplayLeaf 16 3606900630694146231625801214728050996682189648533809251782141327052581350771200301342483380961281145451579692789657293182099378658778986655711829418264851227198144516127627416633850896295819152284588972861546684944650950044819912859197744531808386 (-1038577436720529789/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_0_5 : ReplayLeaf 60 13 := (decodeReplayLeaf 16 3621973078240248958057470013265152602963390731696739950510859489274233241489604143913735151605287912297900513579166522039876761637262871118479513343061208556957332652674041967333978068470847815644205845859592000473922518448041531521523127964766338 (-1042917436047338619/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_0_6 : ReplayLeaf 60 13 := (decodeReplayLeaf 16 3563705545761126492689241166180059628451726001172721885804226285312666314530663446302541763091951436586809492688156668255199516566519636781151719378567036608483138134118754526046008587843746156744180670447135260120721499706518963271687868864258176 (-41045590675343157/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_0_7 : ReplayLeaf 60 13 := (decodeReplayLeaf 16 3602067336060631536770250732165533789589440311958443898293040572646733278953141706708892102754322859762719287187217472471444611421677141149084322603388597416306753334082807464818093194924820074286032072221282802604755851903580024951706219595694210 (-165949715739657/40000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_0_8 : ReplayLeaf 60 13 := (decodeReplayLeaf 16 3358977003736720435112754251690421946744709543810875921471725272530413708671338595612052561367196090358698532538984591384526405408914085126093995624605200279435773213373784328349848227230609367035855155873348708347269234466264890538487289694072960 (-60449366599255359/15625000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_0_9 : ReplayLeaf 60 13 := (decodeReplayLeaf 16 3164357145545628544731896537925638650921862650270019493535267026745621774668077219550774600873144197599139795471595526603279009704411838312882865043782392976976952880328306815430079890354416797327104072295659085568079550197209245643857580732334210 (-14578410932130807/4000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_0_10 : ReplayLeaf 60 13 := (decodeReplayLeaf 16 3557981993060028889086676326322994841851945240143188150289741423037590973690988932080851435538753637805293555280989382985642857354446940842626441696299091275826709116194055262278115455656195505565508047008268732486415447604975251712759329120039042 (-2048983477712305671/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_0_11 : ReplayLeaf 60 13 := (decodeReplayLeaf 16 3595494523161940587531350653265142913216868475814465810331374594272542019796941732838882812814380285652939791594588434885834881039227207339942731672993550214124834723594347492272802529051797018275366450517136428416271399358504915900167006480437376 (-414117257182281999/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_0_12 : ReplayLeaf 60 13 := (decodeReplayLeaf 16 3590340460568500915262430485734535442802369886626026579257491760695917985391129915732487545034954496407876687994859449364252575665183559715302071243821851939713787979968610847399899094586780195512446209219181589199887782118560313413317673222258822 (-2067618190320412533/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_0_13 : ReplayLeaf 60 13 := (decodeReplayLeaf 16 3637801537969611199096893815838211301027969763846585996335294795636271823226057685207782845246188409519712860160865112771799157065348204605320439338449834034305002865730529669876053580415972146118904400615401211028080404827029694772366047666061440 (-2094950224521105621/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p109_0 : ChartTree 60 13 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.split 1 true
                  (.split 2 false
                    (.split 1 false
                      (.split 2 true
                        (.split 1 true
                          (.split 2 false
                            (.leaf leaf_adv330B0Span2p109_0_0)
                            (.leaf leaf_adv330B0Span2p109_0_1))
                          (.leaf leaf_adv330B0Span2p109_0_2))
                        (.leaf leaf_adv330B0Span2p109_0_3))
                      (.leaf leaf_adv330B0Span2p109_0_4))
                    (.leaf leaf_adv330B0Span2p109_0_5))
                  (.leaf leaf_adv330B0Span2p109_0_6))
                (.leaf leaf_adv330B0Span2p109_0_7))
              (.leaf leaf_adv330B0Span2p109_0_8))
            (.leaf leaf_adv330B0Span2p109_0_9))
          (.leaf leaf_adv330B0Span2p109_0_10))
        (.leaf leaf_adv330B0Span2p109_0_11))
      (.leaf leaf_adv330B0Span2p109_0_12))
    (.leaf leaf_adv330B0Span2p109_0_13)

private theorem support_adv330B0Span2p109_0 : ∀ j, ((model_adv330B0Span2p109_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p109_0_0_valid : leaf_adv330B0Span2p109_0_0.Valid model_adv330B0Span2p109_0 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_0) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv330B0Span2p109_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_0_1_valid : leaf_adv330B0Span2p109_0_1.Valid model_adv330B0Span2p109_0 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_0) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv330B0Span2p109_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_0_2_valid : leaf_adv330B0Span2p109_0_2.Valid model_adv330B0Span2p109_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span2p109_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_0_3_valid : leaf_adv330B0Span2p109_0_3.Valid model_adv330B0Span2p109_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv330B0Span2p109_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_0_4_valid : leaf_adv330B0Span2p109_0_4.Valid model_adv330B0Span2p109_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B0Span2p109_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_0_5_valid : leaf_adv330B0Span2p109_0_5.Valid model_adv330B0Span2p109_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv330B0Span2p109_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_0_6_valid : leaf_adv330B0Span2p109_0_6.Valid model_adv330B0Span2p109_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span2p109_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_0_7_valid : leaf_adv330B0Span2p109_0_7.Valid model_adv330B0Span2p109_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv330B0Span2p109_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_0_8_valid : leaf_adv330B0Span2p109_0_8.Valid model_adv330B0Span2p109_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p109_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_0_9_valid : leaf_adv330B0Span2p109_0_9.Valid model_adv330B0Span2p109_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p109_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_0_10_valid : leaf_adv330B0Span2p109_0_10.Valid model_adv330B0Span2p109_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B0Span2p109_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_0_11_valid : leaf_adv330B0Span2p109_0_11.Valid model_adv330B0Span2p109_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv330B0Span2p109_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_0_12_valid : leaf_adv330B0Span2p109_0_12.Valid model_adv330B0Span2p109_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span2p109_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_0_13_valid : leaf_adv330B0Span2p109_0_13.Valid model_adv330B0Span2p109_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B0Span2p109_0_13 (by decide +kernel)

private theorem valid_adv330B0Span2p109_0 : tree_adv330B0Span2p109_0.Valid model_adv330B0Span2p109_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p109_0_0_valid,leaf_adv330B0Span2p109_0_1_valid⟩,leaf_adv330B0Span2p109_0_2_valid⟩,leaf_adv330B0Span2p109_0_3_valid⟩,leaf_adv330B0Span2p109_0_4_valid⟩,leaf_adv330B0Span2p109_0_5_valid⟩,leaf_adv330B0Span2p109_0_6_valid⟩,leaf_adv330B0Span2p109_0_7_valid⟩,leaf_adv330B0Span2p109_0_8_valid⟩,leaf_adv330B0Span2p109_0_9_valid⟩,leaf_adv330B0Span2p109_0_10_valid⟩,leaf_adv330B0Span2p109_0_11_valid⟩,leaf_adv330B0Span2p109_0_12_valid⟩,leaf_adv330B0Span2p109_0_13_valid⟩

theorem middlePrimal_replay_adv330B0Span2p109_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p109_0.orders model_adv330B0Span2p109_0.signs := by
    simpa only [model_adv330B0Span2p109_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p109_0.orders model_adv330B0Span2p109_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p109_0.orders model_adv330B0Span2p109_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p109_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p109_0_0_valid
    · exact cap_adv330B0Span2p109_0_1_valid
    · exact cap_adv330B0Span2p109_0_2_valid
    · exact cap_adv330B0Span2p109_0_3_valid
    · exact cap_adv330B0Span2p109_0_4_valid
    · exact cap_adv330B0Span2p109_0_5_valid
    · exact cap_adv330B0Span2p109_0_6_valid
    · exact cap_adv330B0Span2p109_0_7_valid
    · exact cap_adv330B0Span2p109_0_8_valid
    · exact cap_adv330B0Span2p109_0_9_valid
    · exact cap_adv330B0Span2p109_0_10_valid
    · exact cap_adv330B0Span2p109_0_11_valid
    · exact cap_adv330B0Span2p109_0_12_valid
  have hExtra : model_adv330B0Span2p109_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p109_0.extra.bound := by
    simp only [model_adv330B0Span2p109_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p109_0.signs i (model_adv330B0Span2p109_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p109_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p109_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p109_0 valid_adv330B0Span2p109_0
private def model_adv330B0Span2p109_1 : ChartReplay 64 21 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 867459260504206460111450673816261963185701216321044091182060704844574030745567896573298171921107330801974728876067880475308868181146617609458645013813564219543032546462286793034329139180885352472868457512180932236536252557312923179764432451265238880239392664464248641210945078045592601369491856610803669434442542987773175002162141437601594948275147500396568922865337018172376766942881475783989433017639023835233826343787406236392788570349206944944074768292097605540386816660794196530753786747213968806346212073739329159565884835469021929781834 j.val
  caps := ![cap_adv330B0Span2p109_0_0,cap_adv330B0Span2p109_0_11,cap_adv330B0Span2p109_0_9,cap_adv330B0Span2p109_0_10]
  extra := asRow 0 0

private def leaf_adv330B0Span2p109_1_0 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3641376974192997978999623027726367949076972492091027787417734541784880700617978417081015535157473691476753060242135892148355057380268290164109383027984679559982810299362509462986580126033647346595705931446807210983499107871708511572325071528521856 (-2097009229825008783/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_1_1 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3285720920877464674768516235266588430596141436217898305223472092261270398627344643068026668040954714936726631440038071986430817220599050894006900087076815721418124994483536020250348682660493056221156215833039835215400725302643382695952550370226304 (-1892192772834810436629/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_1_2 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3114564112425137247399044742206438858981939867976294929290710933709189908490904789696749752602718117500650733567088295252212463305093899887334554256741632623517808235993894023631059625742326162126890594136787485567901470909701226367929555239010434 (-1793626390012354983/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_1_3 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3543683009141208970840052695981229857993565513483455807151114281660107617012583809575277866509028829741552939728286394430326587094949032263722132673913149115003017208316734425955145694973783492608832831268552822741013468562278454720872520429502721 (-2040748892742098583/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_1_4 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3420494906735626966624375509746648545170307716356404942086477817489840666402008075032031864473406438037715084664910541938229251499318569722803295115647595490582301012209014383028527024243874202402494471668343794336190012236595884908509668853350528 (-492451720746227727/125000000000000000:ℚ) true)

private def tree_adv330B0Span2p109_1 : ChartTree 21 4 :=
  .split 1 true
    (.split 1 false
      (.split 0 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p109_1_0)
          (.leaf leaf_adv330B0Span2p109_1_1))
        (.leaf leaf_adv330B0Span2p109_1_2))
      (.leaf leaf_adv330B0Span2p109_1_3))
    (.leaf leaf_adv330B0Span2p109_1_4)

private theorem support_adv330B0Span2p109_1 : ∀ j, ((model_adv330B0Span2p109_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p109_1_0_valid : leaf_adv330B0Span2p109_1_0.Valid model_adv330B0Span2p109_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p109_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_1_1_valid : leaf_adv330B0Span2p109_1_1.Valid model_adv330B0Span2p109_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p109_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_1_2_valid : leaf_adv330B0Span2p109_1_2.Valid model_adv330B0Span2p109_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p109_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_1_3_valid : leaf_adv330B0Span2p109_1_3.Valid model_adv330B0Span2p109_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p109_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_1_4_valid : leaf_adv330B0Span2p109_1_4.Valid model_adv330B0Span2p109_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p109_1_4 (by decide +kernel)

private theorem valid_adv330B0Span2p109_1 : tree_adv330B0Span2p109_1.Valid model_adv330B0Span2p109_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p109_1_0_valid,leaf_adv330B0Span2p109_1_1_valid⟩,leaf_adv330B0Span2p109_1_2_valid⟩,leaf_adv330B0Span2p109_1_3_valid⟩,leaf_adv330B0Span2p109_1_4_valid⟩

theorem middlePrimal_replay_adv330B0Span2p109_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p109_1.orders model_adv330B0Span2p109_1.signs := by
    simpa only [model_adv330B0Span2p109_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p109_1.orders model_adv330B0Span2p109_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p109_1.orders model_adv330B0Span2p109_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p109_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p109_0_0_valid
    · exact cap_adv330B0Span2p109_0_11_valid
    · exact cap_adv330B0Span2p109_0_9_valid
    · exact cap_adv330B0Span2p109_0_10_valid
  have hExtra : model_adv330B0Span2p109_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p109_1.extra.bound := by
    simp only [model_adv330B0Span2p109_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p109_1.signs i (model_adv330B0Span2p109_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p109_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p109_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p109_1 valid_adv330B0Span2p109_1
private def cap_adv330B0Span2p109_2_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p109_2_4_valid : cap_adv330B0Span2p109_2_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p109_2_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p109_2_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p109_2_5_valid : cap_adv330B0Span2p109_2_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p109_2_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p109_2 : ChartReplay 64 22 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 58903990308518672733803807946821272292614394037700107813691924330942029797962392602218347553613624089372343640200883521472106533240057507263483473187021080494949818500941021678505870957673279205752828328422060309389209946623194220761889606543650248268490290422492244457407205155056450336925533496358150208814385609858480103498744503387787948818066256434572342551057688678861771749943249246539203879398883520412626733941300228051467143453766402204365616556268508177440643270903396975924101103537371825975581918767376971267437622933972809673363414930043615287206948629005 j.val
  caps := ![cap_adv330B0Span2p109_0_0,cap_adv330B0Span2p109_0_9,cap_adv330B0Span2p109_0_10,cap_adv330B0Span2p109_0_11,cap_adv330B0Span2p109_2_4,cap_adv330B0Span2p109_2_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p109_2_0 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 3641559927839000499737907712905518366703931458530105219419314911859305809296635048010203084531389946237743609718348148023036718962365918424853629460428225782587476505118096590154124100238098031575470719104671919649604785920483280437624982558322818 (-2097114598302072239367/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_2_1 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 3280766976857805974941444545055814571743040380008195189121838098272266845818230043210127409655460974004809427579292222441436011242514321446413718521128251441889731768624097312568693494696115014547775985154252171762206436847522215191174174521442432 (-118083739970616515451/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_2_2 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 3152454062562721995688539310808613524940641040628082107173981422442161586465712412252439546454522414108359850869896785998168748201094258963346541950115574957735975209839104941037212864906741773173401689158339505901749923085020643001959929785454722 (-72617862472345611/20000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_2_3 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 3315950390355856666275517122712446318837265898561320787599278624942867909716510021812659834656865457894519515633782942926454065312763321429493252731035687503913408498537585077033555609355442899440275225268548058817673468743992993812400813021896832 (-1909601403114322233/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_2_4 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 3504647749383982723010154761264005624541623739338137496569427192367540236993709937159670692901619843193114714505266848410992313426803441603520066037514169908271389620037653261465881281542660537493961095190606916079193464827666443565582619709669506 (-2018269118541361371/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_2_5 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 3363679073929949811111977005409839064835498202454967607942412641906137643091121210593914811812579090898207449491489516436114956782751308777872674348527185182535615485042788585185838710313638231575226374264966870956499806037673758745421010759708800 (-1937087578067652987/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p109_2_6 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 3445587270172906893096891923032630068505636865062023378729108997904621910252348763020117204496784519921368156022398451154071226578770876090593757856174906795341282421972729847039856436070293715322400640953967861910587969737096692085280004322328704 (-1984257176571001329/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p109_2 : ChartTree 22 6 :=
  .split 2 false
    (.split 1 true
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv330B0Span2p109_2_0)
              (.leaf leaf_adv330B0Span2p109_2_1))
            (.leaf leaf_adv330B0Span2p109_2_2))
          (.leaf leaf_adv330B0Span2p109_2_3))
        (.leaf leaf_adv330B0Span2p109_2_4))
      (.leaf leaf_adv330B0Span2p109_2_5))
    (.leaf leaf_adv330B0Span2p109_2_6)

private theorem support_adv330B0Span2p109_2 : ∀ j, ((model_adv330B0Span2p109_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p109_2_0_valid : leaf_adv330B0Span2p109_2_0.Valid model_adv330B0Span2p109_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p109_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_2_1_valid : leaf_adv330B0Span2p109_2_1.Valid model_adv330B0Span2p109_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p109_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_2_2_valid : leaf_adv330B0Span2p109_2_2.Valid model_adv330B0Span2p109_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv330B0Span2p109_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_2_3_valid : leaf_adv330B0Span2p109_2_3.Valid model_adv330B0Span2p109_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv330B0Span2p109_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_2_4_valid : leaf_adv330B0Span2p109_2_4.Valid model_adv330B0Span2p109_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p109_2_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_2_5_valid : leaf_adv330B0Span2p109_2_5.Valid model_adv330B0Span2p109_2 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p109_2_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p109_2_6_valid : leaf_adv330B0Span2p109_2_6.Valid model_adv330B0Span2p109_2 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p109_2) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv330B0Span2p109_2_6 (by decide +kernel)

private theorem valid_adv330B0Span2p109_2 : tree_adv330B0Span2p109_2.Valid model_adv330B0Span2p109_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p109_2_0_valid,leaf_adv330B0Span2p109_2_1_valid⟩,leaf_adv330B0Span2p109_2_2_valid⟩,leaf_adv330B0Span2p109_2_3_valid⟩,leaf_adv330B0Span2p109_2_4_valid⟩,leaf_adv330B0Span2p109_2_5_valid⟩,leaf_adv330B0Span2p109_2_6_valid⟩

theorem middlePrimal_replay_adv330B0Span2p109_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p109_2.orders model_adv330B0Span2p109_2.signs := by
    simpa only [model_adv330B0Span2p109_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p109_2.orders model_adv330B0Span2p109_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p109_2.orders model_adv330B0Span2p109_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p109_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p109_0_0_valid
    · exact cap_adv330B0Span2p109_0_9_valid
    · exact cap_adv330B0Span2p109_0_10_valid
    · exact cap_adv330B0Span2p109_0_11_valid
    · exact cap_adv330B0Span2p109_2_4_valid
    · exact cap_adv330B0Span2p109_2_5_valid
  have hExtra : model_adv330B0Span2p109_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p109_2.extra.bound := by
    simp only [model_adv330B0Span2p109_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p109_2.signs i (model_adv330B0Span2p109_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p109_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p109_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p109_2 valid_adv330B0Span2p109_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p109_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p109_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p109_2 p ha hb X h

#print axioms solution
