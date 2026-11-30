-- Prove2me | solution 1 for Hlawka330.advB0Span1p16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:35:28.455488+00:00
-- url     : https://prove2.me/submissions/36a768c2-5ac0-4ff5-8d96-ffd0851b1eff

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span1N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224202940460, 10224202940463), (10449894405970, 10449894405973), (10677061500541, 10677061500544),
  (10905691631365, 10905691631368), (11135772497313, 11135772497316), (11367292078040, 11367292078043), (11600238623640, 11600238623643),
  (11834600644831, 11834600644834), (12070366903616, 12070366903619), (12307526404417, 12307526404420), (12546068385626, 12546068385629),
  (12785982311563, 12785982311566), (13027257864818, 13027257864821), (13269884938942, 13269884938945), (13513853631476, 13513853631479),
  (13759154237298, 13759154237301), (14005777242265, 14005777242268), (14253713317137, 14253713317140), (14502953311765, 14502953311768),
  (14753488249535, 14753488249538), (15005309322039, 15005309322042), (15258407883980, 15258407883983), (15512775448284, 15512775448287),
  (15768403681415, 15768403681418), (16025284398879, 16025284398882), (16283409560908, 16283409560911), (16542771268320, 16542771268323),
  (16803361758538, 16803361758541), (17065173401764, 17065173401767), (17328198697302, 17328198697305), (17592430270018, 17592430270021),
  (17857860866941, 17857860866944), (18124483353978, 18124483353981), (18392290712761, 18392290712764), (18661276037606, 18661276037609),
  (18931432532579, 18931432532582), (19202753508671, 19202753508674), (19475232381071, 19475232381074), (19748862666534, 19748862666537),
  (20023637980843, 20023637980846), (20299552036355, 20299552036358), (20576598639634, 20576598639637), (20854771689161, 20854771689164),
  (21134065173123, 21134065173126), (21414473167273, 21414473167276), (21695989832861, 21695989832864), (21978609414632, 21978609414635),
  (22262326238893, 22262326238896), (22547134711633, 22547134711636), (22833029316709, 22833029316712), (23120004614088, 23120004614091),
  (23408055238142, 23408055238145), (23697175895997, 23697175896000), (23987361365932, 23987361365935), (24278606495825, 24278606495828),
  (24570906201649, 24570906201652), (24864255466011, 24864255466014), (25158649336732, 25158649336735), (25454082925473, 25454082925476),
  (25750551406400, 25750551406403), (26048050014880, 26048050014883), (26346574046228, 26346574046231), (26646118854479, 26646118854482),
  (26946679851197, 26946679851200)
]

def supportGridAdverse375BLower330B0Span1N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span1N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span1N64 : supportGridAdverse375BLower330B0Span1N64.Valid (133/93:ℚ) (133/93:ℚ) := by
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
private def cap_adv330B0Span1p16_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p16_0_0_valid : cap_adv330B0Span1p16_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p16_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p16_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p16_0_1_valid : cap_adv330B0Span1p16_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p16_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p16_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(154531/12500000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p16_0_2_valid : cap_adv330B0Span1p16_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p16_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p16_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(1245071/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p16_0_3_valid : cap_adv330B0Span1p16_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p16_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p16_0_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(2129951/20000000:ℚ),(5907029/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p16_0_4_valid : cap_adv330B0Span1p16_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p16_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p16_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p16_0_5_valid : cap_adv330B0Span1p16_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p16_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p16_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p16_0_6_valid : cap_adv330B0Span1p16_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p16_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p16_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p16_0_7_valid : cap_adv330B0Span1p16_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p16_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p16_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p16_0_8_valid : cap_adv330B0Span1p16_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p16_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p16_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p16_0_9_valid : cap_adv330B0Span1p16_0_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p16_0_9) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p16_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p16_0_10_valid : cap_adv330B0Span1p16_0_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p16_0_10) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p16_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(451176301351/625000000000:ℚ),(7048643/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p16_0_11_valid : cap_adv330B0Span1p16_0_11.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p16_0_11) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p16_0_12 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(46536669259/80000000000:ℚ),(49711611/100000000:ℚ),(34712277/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p16_0_12_valid : cap_adv330B0Span1p16_0_12.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p16_0_12) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span1p16_0 : ChartReplay 64 123 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span1N64 (by decide) (133/93:ℚ) 3139956833262801078809208474939247591132872401202995469545904532160546414965844981832696701166524142754175076425214546569095201188757221645003061133368524856067183267981385883256293503851666076146760184095882341645049529210135072962430922101105849606928505372845368986282853849765490100093076125940217950459248529495849005935461924400209980089384059467131044641363449400789221568463585232308358144555720621585914367624868257940370340123079342792637409737663147201684157321470049799925650485501590471329218465230999576291146621891644525636748518696784565807923265476328359423733384867255110329684092713054938315534500181640284292876882960593347281724720939827250946640934386906644099826184492215286168990090835593717888608872760473045316510543720140235519946838402063231728185473529602873956728052255932518713561703371366919284398631817158032654408755366381955030084578068152967925630026100640076675258497203491692405318795069417260612765584034201466365667486696908272130820352742706845946977043668545957519038384168243721791812455052009916827579499348547677987606028587349037869667992660735093504213472743886711129758604965003985836629849337573217189158500004619377883279921344316832221872143186789315433312654559610690681069289052194300571095324454134371871236373513776517476108507576002564082018027515118420000826194585047818919393661161543533894565570997315105031519680723057676076898288222460300773807811392081744352537026761312973989612001713683456150981035166498797768305040672741674624030230203193296546716201658167340983055892748589921733921820383520936483807406123942007803453600393105516725077343812464069600032344908214517459842742536196627467099653831565042487207250266509177623925482543307209654916033827334636613714929612535272705770892278875572351634069205113289337025235516946007441848655748184912488944525306508056287796131594238421191684220733347403804724104127093002421433914909226309201032996545278036043188292767854700727043802130177877453745062762736712994439919029090190008032693832433572721115246105678823980125570926134961565234715072078922045667279353023924510618973451459485988102955902889774676664539829311302500727360761631387550071978529280386205745243454655111099918071720997499364631878956519427817961758229129291604773969500340941340366342080109598309479235630466584800275785261833022386549035938782816861423355783419570516781058797719069988659161536335430616079627443044341119999194636830199368352335096945757680846304088618756001818525052182138890891180216759849862225196754103896378998747345668950107379698440374242191985530822316360911396242128031198708763662685498507432903404257566167922484385598456599901599815286476490151841186850060484429991652426403030401786373401768404057894323248802012780946107334904451451364324084083026546609661129110232617881800310462055694834351382924168914314080994493113631095663462415396099454372289762673297579428626547896638703893383357643786512269329519334320346669599148527777436235494482621393597202308860312746231711786448303450189731241085610802643859484804875838737436541301173478868468606676587891797043195624505315614391900160627333087813528415702271869908485461101628968473750983597571882457938039477937 j.val
  caps := ![cap_adv330B0Span1p16_0_0,cap_adv330B0Span1p16_0_1,cap_adv330B0Span1p16_0_2,cap_adv330B0Span1p16_0_3,cap_adv330B0Span1p16_0_4,cap_adv330B0Span1p16_0_5,cap_adv330B0Span1p16_0_6,cap_adv330B0Span1p16_0_7,cap_adv330B0Span1p16_0_8,cap_adv330B0Span1p16_0_9,cap_adv330B0Span1p16_0_10,cap_adv330B0Span1p16_0_11,cap_adv330B0Span1p16_0_12]
  extra := asRow 0 0

private def leaf_adv330B0Span1p16_0_0 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3641546201106164309134371694777861593485903223658491560250093578536602389692751321325112312718954114621145308912822838375777293463934512300503103328504975251366237585979323957063222313339185378782830559715901335892682701621737917786785558531248258 (-419421336479958042243/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_1 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3589668606020525407335567153639217625890810814795567760712217714459778388640377849165751476218364598071080011746548713811754485377006098125268743635393751116794918453443156224179453995414381079700130839415391562631637604936570918138882155880681602 (-516807820709839380693/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_2 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3596824922275956739314009766496946990688814779688121989731415582372776130850783367330156657023342534980736126461424425668313205175993862494435326846467146706430591668702764363671510150845048939974331252219694678021262867269440217285007506538426498 (-1035676223569273263/250000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_3 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3623619713148131481774290645325606917871192187009205262899841041690148937088566532808580783453600115537648417432504761296742584918501114524192673958501166154234679867662545828038005303986102479703331170500113964739182604288843277354184540840448130 (-1043391591492571869/250000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_4 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3629540936011459540348484249736482983906976397186298604119945747162444826207322747484354609533347609161240804225210881887468654767397182605697793757480212925834897273554747696164945512382115086465716988107412946155349156041225701707559427397013634 (-1045096537885226937/250000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_5 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3387388006700927502862029914970682059724232719956990555069551724002700947426966475170566150484234551909200950868276479916192017679358630440032757673336975732187304013959466325422477045980996810081660387942755637817905231434149028170121037580529792 (-1950741175483327257/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_6 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3088969590197812626021712155692091252355128098601282226616260548045111052757260270727187200347431864009231480577389742367927437057069694373209035819756528672207648576973560976440617497526862106230810159338608181529788662082150631035981647369715842 (-444721730615957103/125000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_7 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3493124612989093180446163071304850145945725305111967832552383101186794754760569853052931395411446360449379326802699175845814300788793748626119015757314854984612698616373752014067999519839402822113082859130615090593375353427683834654642756882616454 (-2011633159823031933/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_8 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3619597259488427586618967315340615288927618632873983241334139967944068114236830366718775632495117046987714704245675008026469190165980871995192787593533001765735724477467039002828699946294371137626840684531774155330159566496962668954848438493307010 (-2084466655001766483/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_9 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3599521326659183572520181568974180280499830126128672188293684952015925212123209188347588292958688130685216448068207259850651153795299201921905929011503344797359728877797482265209711022177529080740030812679989971921296434941271202138447294789890178 (-1036452655358940687/250000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_10 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3550712685216278032244594249002834331243033462176179534213631858741454627764131962230141084534034076157390788319977898250131353598644657399439700405128091559514657460645783980500779339240923282684751644122196358168419934732253658538141379809771650 (-1022398585224949270539/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_11 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3537690652108285008391746124311157449982477559553852859627420059667235052064464359292565238664121782676843407460471079658788485079376353103527542761934997960556967899723040720535190910490050852452273435545613293254463786998644134922541355066433666 (-63665562588507451821/15625000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_12 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3609427886305001368602662294372814000314501636527409656684471735482793091668406656970208559826907365036032834834605484435498935563182757368055351387850139195588262891813896421324774379029955134188352688208557547626662580156752045761342458864763397 (-2078610280568549283/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_13 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3533499153863936223825307849830416384595161230730863216590840135299634651953108238180172028018263415512185164889264986339673201644190647177051367389884845342860085091784971119777785922889552644920782482523509573588706856014741733314011018800824841 (-1017442113383651979/250000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_14 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3520513586459873273072866506209822063265949549183794237955348288057191877433560255240684123718609610587049397563876331825036600855283806998191864063858648021823406790752426982206148957193143257975992010753301455094493707308883086367501615028666889 (-63356437725257559/15625000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_15 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3553088035123334743883326895167587741277702818315483262190308677653640697158141482880519086862705116478458427029628039550377338377875980743242229130655984740969230533199574772251897675173212409503318826839932581329744461461668990478852347127505162 (-511541269766952286527/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_16 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 2939423946757105662107146625938074863800240917261626721199219078739631213441342352054701223919382765734385545483164963570185918876427243528140425399312281871307825345198044080722583427103444827557122000810450268415617745938461104565713760785068553 (-416790662162832747507/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_17 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 3229014537277440290601003076979607359131841845824207765120157531428263152008146392417444029545389908929995016828045455057938429005067316233989924698809160707731510792089497327452608108408278357253556171002142580524012712677436779219262204647215234 (-16621429681990358763/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_18 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 2649434239107259272821209624554093227324484917123761334802540692358275257062997349218471566256626361679223304594095828446733394657347895397236678568411904618623926967162616359109564934254777828717695693144636870415912894624093953050215048780869762 (-520382195753316597/125000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_19 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 2354321256336863046693097883857808154251613242706758119456622870245719044747139043545383876308570942737852541871478615376546514945914075126281874844017094684891759845884609551482838501090621444370869513361118917507576464507093487455043455748833536 (-82716006670552167/20000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_20 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 2684144926847723622929667826308779863422718971253211222088984210072391542078237039466341464407141359931768728771825972160880399662671389556089287790621658164046907482453214207359822213433734200626024860093039240254503626592898949861667249329242242 (-206438161814512671/50000000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_21 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 2440235783188999352391259840142606305624595148890460631140454859598329259962826006404587537734377393252816972805694722800817632223209319636954109481113507167852949092384669111262766540997682024330268511922863793407347239343340174882609192461516930 (-5205455037395571/1250000000000000:ℚ) true)
private def leaf_adv330B0Span1p16_0_22 : ReplayLeaf 123 13 := (decodeReplayLeaf 16 2716760972460596435683860697011991443965903837605641787428879470639977335502983890054164644982994320137423578558421013543294730786509261696247360936464363814312173775338257799791067964672733398656073576884429165341567216291256815674536140450189442 (-83610880126742117469/20000000000000000000:ℚ) true)

private def tree_adv330B0Span1p16_0 : ChartTree 123 13 :=
  .split 1 false
    (.split 2 true
      (.split 2 false
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.split 2 false
                  (.split 1 true
                    (.split 2 true
                      (.leaf leaf_adv330B0Span1p16_0_0)
                      (.leaf leaf_adv330B0Span1p16_0_1))
                    (.leaf leaf_adv330B0Span1p16_0_2))
                  (.leaf leaf_adv330B0Span1p16_0_3))
                (.leaf leaf_adv330B0Span1p16_0_4))
              (.leaf leaf_adv330B0Span1p16_0_5))
            (.leaf leaf_adv330B0Span1p16_0_6))
          (.leaf leaf_adv330B0Span1p16_0_7))
        (.leaf leaf_adv330B0Span1p16_0_8))
      (.split 2 false
        (.leaf leaf_adv330B0Span1p16_0_9)
        (.split 1 true
          (.leaf leaf_adv330B0Span1p16_0_10)
          (.leaf leaf_adv330B0Span1p16_0_11))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv330B0Span1p16_0_12)
        (.split 2 true
          (.leaf leaf_adv330B0Span1p16_0_13)
          (.leaf leaf_adv330B0Span1p16_0_14)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv330B0Span1p16_0_15)
          (.leaf leaf_adv330B0Span1p16_0_16))
        (.split 1 true
          (.leaf leaf_adv330B0Span1p16_0_17)
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.leaf leaf_adv330B0Span1p16_0_18)
                (.leaf leaf_adv330B0Span1p16_0_19))
              (.split 2 false
                (.leaf leaf_adv330B0Span1p16_0_20)
                (.leaf leaf_adv330B0Span1p16_0_21)))
            (.leaf leaf_adv330B0Span1p16_0_22)))))

private theorem support_adv330B0Span1p16_0 : ∀ j, ((model_adv330B0Span1p16_0.support j).witness).Valid supportGridAdverse375BLower330B0Span1N64 (133/93:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span1p16_0_0_valid : leaf_adv330B0Span1p16_0_0.Valid model_adv330B0Span1p16_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv330B0Span1p16_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_1_valid : leaf_adv330B0Span1p16_0_1.Valid model_adv330B0Span1p16_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span1p16_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_2_valid : leaf_adv330B0Span1p16_0_2.Valid model_adv330B0Span1p16_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span1p16_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_3_valid : leaf_adv330B0Span1p16_0_3.Valid model_adv330B0Span1p16_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv330B0Span1p16_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_4_valid : leaf_adv330B0Span1p16_0_4.Valid model_adv330B0Span1p16_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span1p16_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_5_valid : leaf_adv330B0Span1p16_0_5.Valid model_adv330B0Span1p16_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span1p16_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_6_valid : leaf_adv330B0Span1p16_0_6.Valid model_adv330B0Span1p16_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span1p16_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_7_valid : leaf_adv330B0Span1p16_0_7.Valid model_adv330B0Span1p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span1p16_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_8_valid : leaf_adv330B0Span1p16_0_8.Valid model_adv330B0Span1p16_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span1p16_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_9_valid : leaf_adv330B0Span1p16_0_9.Valid model_adv330B0Span1p16_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false false) leaf_adv330B0Span1p16_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_10_valid : leaf_adv330B0Span1p16_0_10.Valid model_adv330B0Span1p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true false) leaf_adv330B0Span1p16_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_11_valid : leaf_adv330B0Span1p16_0_11.Valid model_adv330B0Span1p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true true) leaf_adv330B0Span1p16_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_12_valid : leaf_adv330B0Span1p16_0_12.Valid model_adv330B0Span1p16_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv330B0Span1p16_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_13_valid : leaf_adv330B0Span1p16_0_13.Valid model_adv330B0Span1p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv330B0Span1p16_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_14_valid : leaf_adv330B0Span1p16_0_14.Valid model_adv330B0Span1p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span1p16_0_14 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_15_valid : leaf_adv330B0Span1p16_0_15.Valid model_adv330B0Span1p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv330B0Span1p16_0_15 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_16_valid : leaf_adv330B0Span1p16_0_16.Valid model_adv330B0Span1p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span1p16_0_16 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_17_valid : leaf_adv330B0Span1p16_0_17.Valid model_adv330B0Span1p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv330B0Span1p16_0_17 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_18_valid : leaf_adv330B0Span1p16_0_18.Valid model_adv330B0Span1p16_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span1p16_0_18 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_19_valid : leaf_adv330B0Span1p16_0_19.Valid model_adv330B0Span1p16_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span1p16_0_19 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_20_valid : leaf_adv330B0Span1p16_0_20.Valid model_adv330B0Span1p16_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_adv330B0Span1p16_0_20 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_21_valid : leaf_adv330B0Span1p16_0_21.Valid model_adv330B0Span1p16_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true) leaf_adv330B0Span1p16_0_21 (by decide +kernel)
private theorem leaf_adv330B0Span1p16_0_22_valid : leaf_adv330B0Span1p16_0_22.Valid model_adv330B0Span1p16_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p16_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_adv330B0Span1p16_0_22 (by decide +kernel)

private theorem valid_adv330B0Span1p16_0 : tree_adv330B0Span1p16_0.Valid model_adv330B0Span1p16_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span1p16_0_0_valid,leaf_adv330B0Span1p16_0_1_valid⟩,leaf_adv330B0Span1p16_0_2_valid⟩,leaf_adv330B0Span1p16_0_3_valid⟩,leaf_adv330B0Span1p16_0_4_valid⟩,leaf_adv330B0Span1p16_0_5_valid⟩,leaf_adv330B0Span1p16_0_6_valid⟩,leaf_adv330B0Span1p16_0_7_valid⟩,leaf_adv330B0Span1p16_0_8_valid⟩,⟨leaf_adv330B0Span1p16_0_9_valid,⟨leaf_adv330B0Span1p16_0_10_valid,leaf_adv330B0Span1p16_0_11_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span1p16_0_12_valid,⟨leaf_adv330B0Span1p16_0_13_valid,leaf_adv330B0Span1p16_0_14_valid⟩⟩,⟨⟨leaf_adv330B0Span1p16_0_15_valid,leaf_adv330B0Span1p16_0_16_valid⟩,⟨leaf_adv330B0Span1p16_0_17_valid,⟨⟨⟨leaf_adv330B0Span1p16_0_18_valid,leaf_adv330B0Span1p16_0_19_valid⟩,⟨leaf_adv330B0Span1p16_0_20_valid,leaf_adv330B0Span1p16_0_21_valid⟩⟩,leaf_adv330B0Span1p16_0_22_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span1p16_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span1p16_0.orders model_adv330B0Span1p16_0.signs := by
    simpa only [model_adv330B0Span1p16_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span1p16_0.orders model_adv330B0Span1p16_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span1p16_0.orders model_adv330B0Span1p16_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span1p16_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span1p16_0_0_valid
    · exact cap_adv330B0Span1p16_0_1_valid
    · exact cap_adv330B0Span1p16_0_2_valid
    · exact cap_adv330B0Span1p16_0_3_valid
    · exact cap_adv330B0Span1p16_0_4_valid
    · exact cap_adv330B0Span1p16_0_5_valid
    · exact cap_adv330B0Span1p16_0_6_valid
    · exact cap_adv330B0Span1p16_0_7_valid
    · exact cap_adv330B0Span1p16_0_8_valid
    · exact cap_adv330B0Span1p16_0_9_valid
    · exact cap_adv330B0Span1p16_0_10_valid
    · exact cap_adv330B0Span1p16_0_11_valid
    · exact cap_adv330B0Span1p16_0_12_valid
  have hExtra : model_adv330B0Span1p16_0.extra.eval (chartPoint p X)≤model_adv330B0Span1p16_0.extra.bound := by
    simp only [model_adv330B0Span1p16_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span1p16_0.signs i (model_adv330B0Span1p16_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span1p16_0 p (33/10 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridAdverse375BLower330B0Span1N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span1N64,support_adv330B0Span1p16_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span1p16_0 valid_adv330B0Span1p16_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(133/40 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span1p16_0 p ha hb X h

#print axioms solution
