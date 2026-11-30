-- Prove2me | solution 1 for Hlawka330.advB0Span1p9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:07:28.663445+00:00
-- url     : https://prove2.me/submissions/1df8ba55-4635-4864-b274-e88941e63bf0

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
private def cap_adv330B0Span1p9_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p9_0_0_valid : cap_adv330B0Span1p9_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p9_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p9_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p9_0_1_valid : cap_adv330B0Span1p9_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p9_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p9_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(2129951/20000000:ℚ),(154531/12500000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p9_0_2_valid : cap_adv330B0Span1p9_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p9_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p9_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p9_0_3_valid : cap_adv330B0Span1p9_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p9_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p9_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(5907029/100000000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p9_0_4_valid : cap_adv330B0Span1p9_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p9_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p9_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p9_0_5_valid : cap_adv330B0Span1p9_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p9_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p9_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p9_0_6_valid : cap_adv330B0Span1p9_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p9_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p9_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p9_0_7_valid : cap_adv330B0Span1p9_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p9_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p9_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p9_0_8_valid : cap_adv330B0Span1p9_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p9_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p9_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p9_0_9_valid : cap_adv330B0Span1p9_0_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p9_0_9) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p9_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p9_0_10_valid : cap_adv330B0Span1p9_0_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p9_0_10) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p9_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4128705228821/5000000000000:ℚ),(10199801/25000000:ℚ),(72769/6250000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p9_0_11_valid : cap_adv330B0Span1p9_0_11.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p9_0_11) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p9_0_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1609332908053/2000000000000:ℚ),(40601759/100000000:ℚ),(9989031/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p9_0_12_valid : cap_adv330B0Span1p9_0_12.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p9_0_12) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span1p9_0 : ChartReplay 64 82 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span1N64 (by decide) (133/93:ℚ) 2164380547989997272703359882352540468582326963601743987458194502858111511164910680730871733820375854703614629839310520995279150450065774988519186675463457141876489485678214713719751809945780534627442592877536688911322882430092425279749349843328846568363304523614152329777460896373850447570634269192993380322071388746136312209018626445129347739910942591436361040270532464011243230494973589590397766689309109987505001725123461601892070951672695665598108927550369172955714836504151463245350793040456567161580314955382769497531322502291531405539329330836108045862769983160306138370087890787428282163752937467192287625567572209797755535219029847590319944859481219923363913150984465003115608538455531694445954468578827050466493427094082228154021361011158619614615448946394297273877081709296085938984404467574175307937684471455451193127061690860569532257565656594147044843359936270172690966450229959292556610506697611473850725887994035601262094311046601273249388987879640971627265175387332793985730150771034099332083871440740325088069858169502078265206591237417520360959739265159358103093804664566652574477892290072190129340686450834125431349112772095813428412040183386967077527395802096051772062527963412550842010644321849830487222611244097411377744568253796296103029128282044379667689867741744838205777588162098316253629017511701876166857329452398460416563769171724238775974436575498583174580129746665820554305690595670475784759733045226509330354514592547468416833390191550863595894560333222948895505813232129160578300958064531486545267763655993202652920467551690250875283635674964545405547982677197356959057053226686803373854220154155464905471852732028958051577580588714383066244247844050950008907425423165617963008426912999975635694529330000182770839179719370760140607319176869250710643458177294144631203685391232453959898135743405862560027500561845143497910932527953251450366770236342494646983612047911283003762186861455787328124883168525161693582851967901372885742545164290065024016193013588422919593211593747073482024754877273809186244220027698314637324449192198837041788439521521030317814994615579921374482955988605557063 j.val
  caps := ![cap_adv330B0Span1p9_0_0,cap_adv330B0Span1p9_0_1,cap_adv330B0Span1p9_0_2,cap_adv330B0Span1p9_0_3,cap_adv330B0Span1p9_0_4,cap_adv330B0Span1p9_0_5,cap_adv330B0Span1p9_0_6,cap_adv330B0Span1p9_0_7,cap_adv330B0Span1p9_0_8,cap_adv330B0Span1p9_0_9,cap_adv330B0Span1p9_0_10,cap_adv330B0Span1p9_0_11,cap_adv330B0Span1p9_0_12]
  extra := asRow 0 0

private def leaf_adv330B0Span1p9_0_0 : ReplayLeaf 82 13 := (decodeReplayLeaf 16 3640834520800110861183587925114210759727376325504058758997432026398328887543939553005076193948441562352207656684902381146685351749899919716356138694147420968379315865828001618991503312379329181556003721004522351862816411577433417150349508021563522 (-65521777219879314483/15625000000000000000:ℚ) true)
private def leaf_adv330B0Span1p9_0_1 : ReplayLeaf 82 13 := (decodeReplayLeaf 16 3621836305803580631959154229095457340582649017416251117221500664417900566126756893412920325777910763953487191969364186121059576973283266031718191163923672749006073609116108869250784194615614065864980008150888965467045942746031226480615508450398338 (-2085756085854092667/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p9_0_2 : ReplayLeaf 82 13 := (decodeReplayLeaf 16 3638266553835510812873514832491418842047637575940088353642979041503285601234170816198029783136676835927787894114969661973113442339617361979407303439013303009676482266067826018069021112173550380420743372432851705147976944639970896589843347970830466 (-1047609002258749761/250000000000000000:ℚ) true)
private def leaf_adv330B0Span1p9_0_3 : ReplayLeaf 82 13 := (decodeReplayLeaf 16 3523781642846063660391135358777772292526210054589038086563984980678042425967844166673392506384290580125971926246520179939219881234187667683258558678340013976607210044989135493439298156846075283449870837964418514132240832423361484633562766945071234 (-40585760493091953/10000000000000000:ℚ) true)
private def leaf_adv330B0Span1p9_0_4 : ReplayLeaf 82 13 := (decodeReplayLeaf 16 3521575389617514751672397745280543908786930932811859111253519587774208517678400347939801184535480248727732092062766051671688684287499863739241823621554815517752692723504137280226567259243144513648972568247974177739907513511082883531799452302618754 (-2028017460725528943/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p9_0_5 : ReplayLeaf 82 13 := (decodeReplayLeaf 16 3331710659218870893885021304736673329138733335912688257594327175323585522106031453177397539345859711483984894575069426954786195982148266132791293287382813131513205640432744724665887696694202147504432897745992157858378068385235499605678561175814274 (-29979335774530839/7812500000000000:ℚ) true)
private def leaf_adv330B0Span1p9_0_6 : ReplayLeaf 82 13 := (decodeReplayLeaf 16 3627008575202054246711844017943829343875383497753397722281941751307383350225751491842086920675132720741780453083858960895986300687495375477690006358197803386866965488837932850408516655522494964102335910333058012478877129388622603684775084575481985 (-2088734724071187213/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p9_0_7 : ReplayLeaf 82 13 := (decodeReplayLeaf 16 3606271493113630901969157774809436262688719617014045440111802052152549600537154647096005893877992522826499656973463609108900221715482930690597534425795406832012746637878156638498713631536437669077226196872673785458767228749911860166379087894233353 (-519198141030125088999/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span1p9_0_8 : ReplayLeaf 82 13 := (decodeReplayLeaf 16 3594242421123647248372703652333991879855917014720246747200459425155479489714568771100238557265768042897108001298490784487977321221160184757714252224917517012910495677260925978076550966933246884666110331016884034305392747590346598259280494532395272 (-413973040297524651/100000000000000000:ℚ) true)
private def leaf_adv330B0Span1p9_0_9 : ReplayLeaf 82 13 := (decodeReplayLeaf 16 3394101629310650565158986411739061583073254473998357722133220918954123723148285195585697267458793868245839486119908092272804505015641390590974480551771790718677075278711257927711571147037474692594316990387910573928986302892743741186110597944721537 (-127685701765098243/31250000000000000:ℚ) true)
private def leaf_adv330B0Span1p9_0_10 : ReplayLeaf 82 13 := (decodeReplayLeaf 16 3477907240316800439139688078681458883813132818057996281232158951231461249605754732570860650982012396840139894350037555306362593832911350898974528611503710340163678587264541032162034729273279443575618601798875164086016750022504897508923023021998347 (-2094580753950062613/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p9_0_11 : ReplayLeaf 82 13 := (decodeReplayLeaf 16 3244669159786782950061896347699174119738847853849319923750479247102482571028501101872317674374648897350495948703412842978815366008195203732405840415484395028961194198480359375045252307524709037468594817182924162544953741105008738714359045792972930 (-2079035209790199633/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p9_0_12 : ReplayLeaf 82 13 := (decodeReplayLeaf 16 2989394072964038777236583920602166654484286554187590784595353980662964579989713206677909058980067979594302543652946964400168373706833645791265519411518328951601650371875243079825352460013468535134444816177452681861945562640419123337215360756777226 (-1018818876389153883/250000000000000000:ℚ) true)
private def leaf_adv330B0Span1p9_0_13 : ReplayLeaf 82 13 := (decodeReplayLeaf 16 2978875540665484569436911832502080716109371086722537572406093151617360446856557726987486652492432656013600006228736470639593190183287915317754978500360240619257551719884463796605699358664213349355853794460921215943792667715137547228282607397667079 (-508870284755268207/125000000000000000:ℚ) true)
private def leaf_adv330B0Span1p9_0_14 : ReplayLeaf 82 13 := (decodeReplayLeaf 16 2288266524877391998474735679379011409625904161573844032196568770901851560340714957429227313904086470288371210602363781416629869760565214175644915715362652699225731434685611366935448602528032832573835493406647742712159373243096375540854801409036554 (-2025902066585285482089/500000000000000000000:ℚ) true)

private def tree_adv330B0Span1p9_0 : ChartTree 82 13 :=
  .split 1 false
    (.split 0 true
      (.split 0 false
        (.split 1 true
          (.split 1 true
            (.split 0 true
              (.split 0 false
                (.split 1 false
                  (.leaf leaf_adv330B0Span1p9_0_0)
                  (.leaf leaf_adv330B0Span1p9_0_1))
                (.leaf leaf_adv330B0Span1p9_0_2))
              (.leaf leaf_adv330B0Span1p9_0_3))
            (.leaf leaf_adv330B0Span1p9_0_4))
          (.leaf leaf_adv330B0Span1p9_0_5))
        (.leaf leaf_adv330B0Span1p9_0_6))
      (.leaf leaf_adv330B0Span1p9_0_7))
    (.split 0 false
      (.split 1 true
        (.leaf leaf_adv330B0Span1p9_0_8)
        (.leaf leaf_adv330B0Span1p9_0_9))
      (.split 1 true
        (.split 0 true
          (.split 0 true
            (.leaf leaf_adv330B0Span1p9_0_10)
            (.leaf leaf_adv330B0Span1p9_0_11))
          (.leaf leaf_adv330B0Span1p9_0_12))
        (.split 0 true
          (.leaf leaf_adv330B0Span1p9_0_13)
          (.leaf leaf_adv330B0Span1p9_0_14))))

private theorem support_adv330B0Span1p9_0 : ∀ j, ((model_adv330B0Span1p9_0.support j).witness).Valid supportGridAdverse375BLower330B0Span1N64 (133/93:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span1p9_0_0_valid : leaf_adv330B0Span1p9_0_0.Valid model_adv330B0Span1p9_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p9_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span1p9_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span1p9_0_1_valid : leaf_adv330B0Span1p9_0_1.Valid model_adv330B0Span1p9_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p9_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span1p9_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span1p9_0_2_valid : leaf_adv330B0Span1p9_0_2.Valid model_adv330B0Span1p9_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p9_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span1p9_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span1p9_0_3_valid : leaf_adv330B0Span1p9_0_3.Valid model_adv330B0Span1p9_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p9_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span1p9_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span1p9_0_4_valid : leaf_adv330B0Span1p9_0_4.Valid model_adv330B0Span1p9_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p9_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 true true) leaf_adv330B0Span1p9_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span1p9_0_5_valid : leaf_adv330B0Span1p9_0_5.Valid model_adv330B0Span1p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span1p9_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span1p9_0_6_valid : leaf_adv330B0Span1p9_0_6.Valid model_adv330B0Span1p9_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p9_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span1p9_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span1p9_0_7_valid : leaf_adv330B0Span1p9_0_7.Valid model_adv330B0Span1p9_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p9_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span1p9_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span1p9_0_8_valid : leaf_adv330B0Span1p9_0_8.Valid model_adv330B0Span1p9_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p9_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_adv330B0Span1p9_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span1p9_0_9_valid : leaf_adv330B0Span1p9_0_9.Valid model_adv330B0Span1p9_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p9_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span1p9_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span1p9_0_10_valid : leaf_adv330B0Span1p9_0_10.Valid model_adv330B0Span1p9_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p9_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 0 true false) leaf_adv330B0Span1p9_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span1p9_0_11_valid : leaf_adv330B0Span1p9_0_11.Valid model_adv330B0Span1p9_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p9_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 0 true true) leaf_adv330B0Span1p9_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span1p9_0_12_valid : leaf_adv330B0Span1p9_0_12.Valid model_adv330B0Span1p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span1p9_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span1p9_0_13_valid : leaf_adv330B0Span1p9_0_13.Valid model_adv330B0Span1p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false) leaf_adv330B0Span1p9_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span1p9_0_14_valid : leaf_adv330B0Span1p9_0_14.Valid model_adv330B0Span1p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) leaf_adv330B0Span1p9_0_14 (by decide +kernel)

private theorem valid_adv330B0Span1p9_0 : tree_adv330B0Span1p9_0.Valid model_adv330B0Span1p9_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span1p9_0_0_valid,leaf_adv330B0Span1p9_0_1_valid⟩,leaf_adv330B0Span1p9_0_2_valid⟩,leaf_adv330B0Span1p9_0_3_valid⟩,leaf_adv330B0Span1p9_0_4_valid⟩,leaf_adv330B0Span1p9_0_5_valid⟩,leaf_adv330B0Span1p9_0_6_valid⟩,leaf_adv330B0Span1p9_0_7_valid⟩,⟨⟨leaf_adv330B0Span1p9_0_8_valid,leaf_adv330B0Span1p9_0_9_valid⟩,⟨⟨⟨leaf_adv330B0Span1p9_0_10_valid,leaf_adv330B0Span1p9_0_11_valid⟩,leaf_adv330B0Span1p9_0_12_valid⟩,⟨leaf_adv330B0Span1p9_0_13_valid,leaf_adv330B0Span1p9_0_14_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span1p9_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span1p9_0.orders model_adv330B0Span1p9_0.signs := by
    simpa only [model_adv330B0Span1p9_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span1p9_0.orders model_adv330B0Span1p9_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span1p9_0.orders model_adv330B0Span1p9_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span1p9_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span1p9_0_0_valid
    · exact cap_adv330B0Span1p9_0_1_valid
    · exact cap_adv330B0Span1p9_0_2_valid
    · exact cap_adv330B0Span1p9_0_3_valid
    · exact cap_adv330B0Span1p9_0_4_valid
    · exact cap_adv330B0Span1p9_0_5_valid
    · exact cap_adv330B0Span1p9_0_6_valid
    · exact cap_adv330B0Span1p9_0_7_valid
    · exact cap_adv330B0Span1p9_0_8_valid
    · exact cap_adv330B0Span1p9_0_9_valid
    · exact cap_adv330B0Span1p9_0_10_valid
    · exact cap_adv330B0Span1p9_0_11_valid
    · exact cap_adv330B0Span1p9_0_12_valid
  have hExtra : model_adv330B0Span1p9_0.extra.eval (chartPoint p X)≤model_adv330B0Span1p9_0.extra.bound := by
    simp only [model_adv330B0Span1p9_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span1p9_0.signs i (model_adv330B0Span1p9_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span1p9_0 p (33/10 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridAdverse375BLower330B0Span1N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span1N64,support_adv330B0Span1p9_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span1p9_0 valid_adv330B0Span1p9_0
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
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span1p9_0 p ha hb X h

#print axioms solution
