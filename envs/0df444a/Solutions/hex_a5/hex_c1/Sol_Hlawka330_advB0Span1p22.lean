-- Prove2me | solution 1 for Hlawka330.advB0Span1p22
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:42:34.449011+00:00
-- url     : https://prove2.me/submissions/90bbd1b2-5669-4d86-a825-3d87ba5a91a5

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
private def cap_adv330B0Span1p22_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p22_0_0_valid : cap_adv330B0Span1p22_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p22_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p22_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p22_0_1_valid : cap_adv330B0Span1p22_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p22_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p22_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(154531/12500000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p22_0_2_valid : cap_adv330B0Span1p22_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p22_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p22_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(2129951/20000000:ℚ),(154531/12500000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p22_0_3_valid : cap_adv330B0Span1p22_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p22_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p22_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(1245071/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p22_0_4_valid : cap_adv330B0Span1p22_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p22_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p22_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(5907029/100000000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p22_0_5_valid : cap_adv330B0Span1p22_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p22_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p22_0_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(2129951/20000000:ℚ),(5907029/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p22_0_6_valid : cap_adv330B0Span1p22_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p22_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p22_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p22_0_7_valid : cap_adv330B0Span1p22_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p22_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p22_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p22_0_8_valid : cap_adv330B0Span1p22_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p22_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p22_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p22_0_9_valid : cap_adv330B0Span1p22_0_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p22_0_9) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p22_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p22_0_10_valid : cap_adv330B0Span1p22_0_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p22_0_10) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p22_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p22_0_11_valid : cap_adv330B0Span1p22_0_11.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p22_0_11) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p22_0_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p22_0_12_valid : cap_adv330B0Span1p22_0_12.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p22_0_12) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span1p22_0 : ChartReplay 64 62 13 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span1N64 (by decide) (133/93:ℚ) 661072248389509633389246690415258317326891258584290901638938287804280875681352761344635952928747300747591407640755820644248995148218448981309285295928041834098962115159937281199181796306142202908764200174019304846075074830076181375939040326237098906972230394520161148844507439757383125834567177425950044246790202216643155215840067230649439048986955032355293112874219193628064723059290467682391470332626039517681834730565403745483720794703987973647761846420748075201280063378546917326639193460653544999455667453616124227452837781840697362597983763875391455112014255462196406514883231158195324200603373261555589631989179365602322775020943211770649405930955815326374962124548741562359756363289947442743910087841219259861955790481164979070224723376528855584958354410869414220307009242252006630238457042341130784760494241583072752386517602053585633598597112805550893424969253685919374443541182373995899402678601350078008831608955675898802033277195834628433708249702520604607314258996659211844436705196373171507430505535716321117501805995644915000336827107261649167076840023953305971954920530364254972347905706047018367624641919335908453148735701171212994080619262956218335279768098669776629072195195923693374180880417805355103228524104677891052971808222415054731395257641172721262855771470622057459351640015810910014125108498346059186532868608921261302747215988772024751652890233181521304394514843095255517474513767996032899499832464066396039457454025495772761342872759597833993501493821439455993113051024280042191214247284172355219020397553667986238019143933267897096854584056311765165877480952157983086059343 j.val
  caps := ![cap_adv330B0Span1p22_0_0,cap_adv330B0Span1p22_0_1,cap_adv330B0Span1p22_0_2,cap_adv330B0Span1p22_0_3,cap_adv330B0Span1p22_0_4,cap_adv330B0Span1p22_0_5,cap_adv330B0Span1p22_0_6,cap_adv330B0Span1p22_0_7,cap_adv330B0Span1p22_0_8,cap_adv330B0Span1p22_0_9,cap_adv330B0Span1p22_0_10,cap_adv330B0Span1p22_0_11,cap_adv330B0Span1p22_0_12]
  extra := asRow 0 0

private def leaf_adv330B0Span1p22_0_0 : ReplayLeaf 62 13 := (decodeReplayLeaf 16 3640728040944636226520660197344262311849992315726969712684243319500575838924022400386511336602103930476330481592013004233272090927740411488522350605035159060556451514669198323608405414698682127197627860132060775194936840520364151259624053747949698 (-104831777376944454039/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span1p22_0_1 : ReplayLeaf 62 13 := (decodeReplayLeaf 16 3593472187315855566337575359161443380143464094455562441689411517228528009534134543251578949276594280526215290140557191151404830436643855882657893113548492679814846637684313966989000539907891399519021854393647815639507075237602694622787034785349760 (-517355419565159493/125000000000000000:ℚ) true)
private def leaf_adv330B0Span1p22_0_2 : ReplayLeaf 62 13 := (decodeReplayLeaf 16 3624261952335129049069387476151153870954327854491124693575078401301091918331955754496776457307089860780008940768431949794386930330905271133358502677476565946688714892177054031861656027189495759725950546276068689872040018137122744758042250431852672 (-521788243527658119/125000000000000000:ℚ) true)
private def leaf_adv330B0Span1p22_0_3 : ReplayLeaf 62 13 := (decodeReplayLeaf 16 3546317369733893187357914785523301212375258919919167870044527305200128613644673109721117746013411894535885527662003881762087796056956486128541079643778417969155095359198698737997373797922063484774788092281239730849097737063301866486909810809360512 (-1021132987264493919/250000000000000000:ℚ) true)
private def leaf_adv330B0Span1p22_0_4 : ReplayLeaf 62 13 := (decodeReplayLeaf 16 3621154787844063868788331996421117021454880665971662059897206496613729110672855433002561773019731578707221800045440626470240010635597134008902066459440528964028700192509070497252500266716355366915447296253710383336149346278100992033530571697442946 (-260670449562894789/62500000000000000:ℚ) true)
private def leaf_adv330B0Span1p22_0_5 : ReplayLeaf 62 13 := (decodeReplayLeaf 16 3352762153815963111870725376404161128760848924725797827332751446762340961356403433500293596427787321112000912774946184023476224544605041800022761339895844036567586448816120202471062455701358184577342210085998197478261843697831755439871317924929664 (-1930800702665083383/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p22_0_6 : ReplayLeaf 62 13 := (decodeReplayLeaf 16 3020495828127363686775967544723081489554222108299494139272462752154427337634705404088932098135738462040472242510624335546394939282308560952903905519172663256000671414294233065516785426801872207361546290561983009936060251392127444808998202862813314 (-13915631901244839/4000000000000000:ℚ) true)
private def leaf_adv330B0Span1p22_0_7 : ReplayLeaf 62 13 := (decodeReplayLeaf 16 3624671670565712401705514944362257135979750820990366361878098334116142662386829240812136024024497508309140065853324942861230578618187003149522393054860937264199782174058731168415863431756758222676220497434060053603575217294257017120242608609345666 (-521847232281233751/125000000000000000:ℚ) true)
private def leaf_adv330B0Span1p22_0_8 : ReplayLeaf 62 13 := (decodeReplayLeaf 16 3641380985420430399212668757789871067540747156427056597544148642845169515210696575768904974143785930218097716544990296939393537070321437754016764257046282020681526475437365725342767495797139960254930666806210217252157372062870244521551476536025218 (-2097011586741767559/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p22_0_9 : ReplayLeaf 62 13 := (decodeReplayLeaf 16 3611167743180286935394305927827360934647400032626959588417649119953407241598734867885545589259230781958640862543434992884160988570584666171255084992400554499192863020138520519387975954776027130896555291404753207695004347797730467975523527383445634 (-1039806126439364571/250000000000000000:ℚ) true)
private def leaf_adv330B0Span1p22_0_10 : ReplayLeaf 62 13 := (decodeReplayLeaf 16 2930579580972901073133556737585650714089746968337115425852517858612993869342603327882785976100943651620974802713122907215109619366913751503038974713652434917180431047828691875803701999606399788779093823822480203349820224879935470527223210333507714 (-404212490481222321/100000000000000000:ℚ) true)
private def leaf_adv330B0Span1p22_0_11 : ReplayLeaf 62 13 := (decodeReplayLeaf 16 1789557859269031641911024890697997411387896594484071793542183089564641428024766964750048731202672993322051774675622292797114442923286787556732442673498427820135663465031476996185203373581759350256188796188987701404468497625926456546656976541139074 (-413476439739804729/100000000000000000:ℚ) true)
private def leaf_adv330B0Span1p22_0_12 : ReplayLeaf 62 13 := (decodeReplayLeaf 16 3639519098671636820703792151624680139706255925992796360167806695957693888275904245222622810250019384422095767953064165677384129019882518107652698199494458472590041642426376408858570944798694649099547056920342713254729536031263261320351370897318018 (-523984830617897127/125000000000000000:ℚ) true)

private def tree_adv330B0Span1p22_0 : ChartTree 62 13 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 1 false
                    (.split 2 true
                      (.leaf leaf_adv330B0Span1p22_0_0)
                      (.leaf leaf_adv330B0Span1p22_0_1))
                    (.leaf leaf_adv330B0Span1p22_0_2))
                  (.leaf leaf_adv330B0Span1p22_0_3))
                (.leaf leaf_adv330B0Span1p22_0_4))
              (.leaf leaf_adv330B0Span1p22_0_5))
            (.leaf leaf_adv330B0Span1p22_0_6))
          (.leaf leaf_adv330B0Span1p22_0_7))
        (.leaf leaf_adv330B0Span1p22_0_8))
      (.split 1 false
        (.leaf leaf_adv330B0Span1p22_0_9)
        (.split 2 false
          (.leaf leaf_adv330B0Span1p22_0_10)
          (.leaf leaf_adv330B0Span1p22_0_11))))
    (.leaf leaf_adv330B0Span1p22_0_12)

private theorem support_adv330B0Span1p22_0 : ∀ j, ((model_adv330B0Span1p22_0.support j).witness).Valid supportGridAdverse375BLower330B0Span1N64 (133/93:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span1p22_0_0_valid : leaf_adv330B0Span1p22_0_0.Valid model_adv330B0Span1p22_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p22_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false) leaf_adv330B0Span1p22_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span1p22_0_1_valid : leaf_adv330B0Span1p22_0_1.Valid model_adv330B0Span1p22_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p22_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv330B0Span1p22_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span1p22_0_2_valid : leaf_adv330B0Span1p22_0_2.Valid model_adv330B0Span1p22_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p22_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span1p22_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span1p22_0_3_valid : leaf_adv330B0Span1p22_0_3.Valid model_adv330B0Span1p22_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p22_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span1p22_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span1p22_0_4_valid : leaf_adv330B0Span1p22_0_4.Valid model_adv330B0Span1p22_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p22_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv330B0Span1p22_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span1p22_0_5_valid : leaf_adv330B0Span1p22_0_5.Valid model_adv330B0Span1p22_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p22_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span1p22_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span1p22_0_6_valid : leaf_adv330B0Span1p22_0_6.Valid model_adv330B0Span1p22_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p22_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span1p22_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span1p22_0_7_valid : leaf_adv330B0Span1p22_0_7.Valid model_adv330B0Span1p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B0Span1p22_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span1p22_0_8_valid : leaf_adv330B0Span1p22_0_8.Valid model_adv330B0Span1p22_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p22_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span1p22_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span1p22_0_9_valid : leaf_adv330B0Span1p22_0_9.Valid model_adv330B0Span1p22_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p22_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false false) leaf_adv330B0Span1p22_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span1p22_0_10_valid : leaf_adv330B0Span1p22_0_10.Valid model_adv330B0Span1p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 2 false false) leaf_adv330B0Span1p22_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span1p22_0_11_valid : leaf_adv330B0Span1p22_0_11.Valid model_adv330B0Span1p22_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p22_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 2 false true) leaf_adv330B0Span1p22_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span1p22_0_12_valid : leaf_adv330B0Span1p22_0_12.Valid model_adv330B0Span1p22_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p22_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span1p22_0_12 (by decide +kernel)

private theorem valid_adv330B0Span1p22_0 : tree_adv330B0Span1p22_0.Valid model_adv330B0Span1p22_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span1p22_0_0_valid,leaf_adv330B0Span1p22_0_1_valid⟩,leaf_adv330B0Span1p22_0_2_valid⟩,leaf_adv330B0Span1p22_0_3_valid⟩,leaf_adv330B0Span1p22_0_4_valid⟩,leaf_adv330B0Span1p22_0_5_valid⟩,leaf_adv330B0Span1p22_0_6_valid⟩,leaf_adv330B0Span1p22_0_7_valid⟩,leaf_adv330B0Span1p22_0_8_valid⟩,⟨leaf_adv330B0Span1p22_0_9_valid,⟨leaf_adv330B0Span1p22_0_10_valid,leaf_adv330B0Span1p22_0_11_valid⟩⟩⟩,leaf_adv330B0Span1p22_0_12_valid⟩

theorem middlePrimal_replay_adv330B0Span1p22_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span1p22_0.orders model_adv330B0Span1p22_0.signs := by
    simpa only [model_adv330B0Span1p22_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span1p22_0.orders model_adv330B0Span1p22_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span1p22_0.orders model_adv330B0Span1p22_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span1p22_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span1p22_0_0_valid
    · exact cap_adv330B0Span1p22_0_1_valid
    · exact cap_adv330B0Span1p22_0_2_valid
    · exact cap_adv330B0Span1p22_0_3_valid
    · exact cap_adv330B0Span1p22_0_4_valid
    · exact cap_adv330B0Span1p22_0_5_valid
    · exact cap_adv330B0Span1p22_0_6_valid
    · exact cap_adv330B0Span1p22_0_7_valid
    · exact cap_adv330B0Span1p22_0_8_valid
    · exact cap_adv330B0Span1p22_0_9_valid
    · exact cap_adv330B0Span1p22_0_10_valid
    · exact cap_adv330B0Span1p22_0_11_valid
    · exact cap_adv330B0Span1p22_0_12_valid
  have hExtra : model_adv330B0Span1p22_0.extra.eval (chartPoint p X)≤model_adv330B0Span1p22_0.extra.bound := by
    simp only [model_adv330B0Span1p22_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span1p22_0.signs i (model_adv330B0Span1p22_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span1p22_0 p (33/10 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridAdverse375BLower330B0Span1N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span1N64,support_adv330B0Span1p22_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span1p22_0 valid_adv330B0Span1p22_0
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span1p22_0 p ha hb X h

#print axioms solution
