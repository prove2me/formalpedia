-- Prove2me | solution 1 for Hlawka330.advB0Span1p18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:40:35.933228+00:00
-- url     : https://prove2.me/submissions/943ae70f-6063-4320-8855-666a069a2ce2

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
private def cap_adv330B0Span1p18_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p18_0_0_valid : cap_adv330B0Span1p18_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p18_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p18_0_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(2129951/20000000:ℚ),(154531/12500000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p18_0_1_valid : cap_adv330B0Span1p18_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p18_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p18_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(5907029/100000000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p18_0_2_valid : cap_adv330B0Span1p18_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p18_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p18_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p18_0_3_valid : cap_adv330B0Span1p18_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p18_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p18_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p18_0_4_valid : cap_adv330B0Span1p18_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p18_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p18_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(154531/12500000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p18_0_5_valid : cap_adv330B0Span1p18_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p18_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p18_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(1245071/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p18_0_6_valid : cap_adv330B0Span1p18_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p18_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p18_0_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(2129951/20000000:ℚ),(5907029/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p18_0_7_valid : cap_adv330B0Span1p18_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p18_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p18_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p18_0_8_valid : cap_adv330B0Span1p18_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p18_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p18_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p18_0_9_valid : cap_adv330B0Span1p18_0_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p18_0_9) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p18_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p18_0_10_valid : cap_adv330B0Span1p18_0_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p18_0_10) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p18_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p18_0_11_valid : cap_adv330B0Span1p18_0_11.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p18_0_11) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span1p18_0 : ChartReplay 64 73 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span1N64 (by decide) (133/93:ℚ) 79036411267954391699954475300250269974318714578646969796982787299483703374024924241235646411923960240323376202732661761723641924391315654426364627000341659761258539944855907777907481851553567811998679468462244917244188846534254310360616870275103163338027568010217548221222779598419085705504143692647391600414108727016490123461813328744092957095684881407191659770756953141845395558612984182418360796419661448681719120455925524963795546239199512184237369086149193519148568823883173902396905526172849368485187017018834255572447511132299507715984724619579212714183861023895173859885722076811321963411293932804346937946364244337978780275563727093732245259836023150054074132339596723080784570036307763684052602201715652487153890065540181661545617618260020122767199091595995493358938610248971279666593409032631953034809126993538532622335385014086243317453961357566558419368492722288183490901893503672132072804922979135690475821083585835937906429985412025782613751734649900957227693385344109053985614845987065774518760593075710771834451616087729855160361155411582170496791140777011896025764972206541243634261279976006174894677134279135336013559314196301842988770731276034394576216925156262237529296805542461940371696284047698980815734317986358134588294962675107222454304210608361456078839469162364204130888358892998606922805114942813105819604539686685048074316131447235355798053918765723793472241667077365528129235738242510818477581284043450670808352150227970159975351930597274722397381276418093870765702721986203715525241105366393950955025295453972730622033676201948714318592300876083016623997301217149203908177076952133999504028282732779435273747638422502188153680187709231840429141138995899782845711236162360683355421504431470360932505552489222037783226284205098659763353980318374719700841515567426132210534201647837292831411126010918318843856091353800597166132996076841473020109720985543131679 j.val
  caps := ![cap_adv330B0Span1p18_0_0,cap_adv330B0Span1p18_0_1,cap_adv330B0Span1p18_0_2,cap_adv330B0Span1p18_0_3,cap_adv330B0Span1p18_0_4,cap_adv330B0Span1p18_0_5,cap_adv330B0Span1p18_0_6,cap_adv330B0Span1p18_0_7,cap_adv330B0Span1p18_0_8,cap_adv330B0Span1p18_0_9,cap_adv330B0Span1p18_0_10,cap_adv330B0Span1p18_0_11]
  extra := asRow 0 0

private def leaf_adv330B0Span1p18_0_0 : ReplayLeaf 73 12 := (decodeReplayLeaf 16 3641188889301514449827048432729575084033437449382029566218590360740235779029296302083451032524130884262792708715154720816151034522874555711044804211728983178485439608085150305254062915387164181042356864475141498332794168975438168492033075497390210 (-1048450451731918017/250000000000000000:ℚ) true)
private def leaf_adv330B0Span1p18_0_1 : ReplayLeaf 73 12 := (decodeReplayLeaf 16 3601587759960092144010582261566337844767801819085080974098262181172381117267602814082661054878547505668215175838375401317916180963573850470086850566600321197160150062643526375809308198045987604503600912911613541477883327447271923794831696887218304 (-41481905364978682077/10000000000000000000:ℚ) true)
private def leaf_adv330B0Span1p18_0_2 : ReplayLeaf 73 12 := (decodeReplayLeaf 16 3532862332438664788820677833102654167959136505158511311998568520125084250218634934731995772718201812103763782728299940456132707016078769092689406555916352017799273718982744877364232811939669114603455187459693232305321833053756099006109294786564226 (-20345174496195297/5000000000000000:ℚ) true)
private def leaf_adv330B0Span1p18_0_3 : ReplayLeaf 73 12 := (decodeReplayLeaf 16 3628087986085307749911425003349618313687960753227668333401170928169785035760707037623560026201863708668790588613783589859398512380626773081147040989142156854626000584589502190485549156430192576965871932723935947692089858074509048013691090396385410 (-8357425471262127/2000000000000000:ℚ) true)
private def leaf_adv330B0Span1p18_0_4 : ReplayLeaf 73 12 := (decodeReplayLeaf 16 3609451432730968100297048239900381439431512223316276093273249600740238215289344301884069859259925760877435371897992989070839202075631555367895342176073829938105207298707666554376840128815724995162582069820757877269500377636764569150271117582123136 (-41572476649966551/10000000000000000:ℚ) true)
private def leaf_adv330B0Span1p18_0_5 : ReplayLeaf 73 12 := (decodeReplayLeaf 16 3545688414481897538793691940702071581158135373272135807741619571550683991084719790516403958693664453032237421360285474358714841130220357950445052252561279478748849920889457893095313704411988386259166692476659088024771062218052383589392841615863938 (-63809493850147959/15625000000000000:ℚ) true)
private def leaf_adv330B0Span1p18_0_6 : ReplayLeaf 73 12 := (decodeReplayLeaf 16 3626772694191491115970671049590746306469376631093004683040200949471058517133312832962247724454300466690392742020156613510873167828429777162785413135062754681289128580740188441866653331654884980121884093351489257145758678190861073821080966436417664 (-4177197719324151/1000000000000000:ℚ) true)
private def leaf_adv330B0Span1p18_0_7 : ReplayLeaf 73 12 := (decodeReplayLeaf 16 3557400859974045091673886187591730771458188408842140612376422002510621385018949344557918029932390046878150960494753858392511928973467998950338668676201090591916704923520112817133099514332907209032647116789108381078564922937087462935898337134948482 (-2048648766233363619/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p18_0_8 : ReplayLeaf 73 12 := (decodeReplayLeaf 16 3453021897890116683263719752508184550228522927181558619261215421751368400483588015500878785242283760628720013677757604427562865403333643480217502551988017910905492696856025365519317633747796495877965364737181334976224006313277301974960455602630786 (-1590830939474787/400000000000000:ℚ) true)
private def leaf_adv330B0Span1p18_0_9 : ReplayLeaf 73 12 := (decodeReplayLeaf 16 3603843658639846831043801731815227690909503565282318200022460404636691432086338215492933324505521052589588274869828829593439074870467754844073187970406940995201098713354118179664441350728591829715091301532496550481596297311031547396774520517435522 (-2075394396110858421/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p18_0_10 : ReplayLeaf 73 12 := (decodeReplayLeaf 16 3599700581640929962401324504305198166051583307127599847373950816571050153634007423594620886256120987587054244608597183190506871476655443489867957142622254159063123345516397822836343694088336455866516295295329034127138323502722328524205516061180034 (-2073008469206697609/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p18_0_11 : ReplayLeaf 73 12 := (decodeReplayLeaf 16 3622179656453011796778438485860425922237820418702065061692993243907135412566479576963632427728666006452124695349814392018254881434433427905714126675391626819014431269783046736851294931736784517580683907904930312718557252621642279388341424316182658 (-1042976919406102869/250000000000000000:ℚ) true)
private def leaf_adv330B0Span1p18_0_12 : ReplayLeaf 73 12 := (decodeReplayLeaf 16 3639600495332194719472210085398523552946054302481121849268040932343632447221380476982978199090813408524686063109629358541406152362554884478263050760247500254018714958970520721459845272765308954212625482541488107673891720439759706716636272786546818 (-2095986208397284167/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p18_0_13 : ReplayLeaf 73 12 := (decodeReplayLeaf 16 3476432957953849694594317333625774894658724721456950630673002452788874470021607685915224621747400746244220694925442938584943804954882161481940208333922937935182826800000398994709883367629965802792693203673524917527204711021893092490924247003611264 (-2064549929664198060687/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span1p18_0_14 : ReplayLeaf 73 12 := (decodeReplayLeaf 16 3461262339523381674424023994688256596471341332377850087417137248235302485867464443191147206446711257485698862130661171318644050330781967574073139404921602342771525120817135854619060438514046837060695228683977634408389891374499764555309660800323714 (-3189254749956690333/800000000000000000:ℚ) true)

private def tree_adv330B0Span1p18_0 : ChartTree 73 12 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 2 true
                    (.split 1 false
                      (.split 0 true
                        (.split 0 false
                          (.leaf leaf_adv330B0Span1p18_0_0)
                          (.leaf leaf_adv330B0Span1p18_0_1))
                        (.leaf leaf_adv330B0Span1p18_0_2))
                      (.leaf leaf_adv330B0Span1p18_0_3))
                    (.leaf leaf_adv330B0Span1p18_0_4))
                  (.leaf leaf_adv330B0Span1p18_0_5))
                (.leaf leaf_adv330B0Span1p18_0_6))
              (.leaf leaf_adv330B0Span1p18_0_7))
            (.leaf leaf_adv330B0Span1p18_0_8))
          (.leaf leaf_adv330B0Span1p18_0_9))
        (.leaf leaf_adv330B0Span1p18_0_10))
      (.leaf leaf_adv330B0Span1p18_0_11))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv330B0Span1p18_0_12)
        (.leaf leaf_adv330B0Span1p18_0_13))
      (.leaf leaf_adv330B0Span1p18_0_14))

private theorem support_adv330B0Span1p18_0 : ∀ j, ((model_adv330B0Span1p18_0.support j).witness).Valid supportGridAdverse375BLower330B0Span1N64 (133/93:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span1p18_0_0_valid : leaf_adv330B0Span1p18_0_0.Valid model_adv330B0Span1p18_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p18_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span1p18_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span1p18_0_1_valid : leaf_adv330B0Span1p18_0_1.Valid model_adv330B0Span1p18_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p18_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span1p18_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span1p18_0_2_valid : leaf_adv330B0Span1p18_0_2.Valid model_adv330B0Span1p18_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p18_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span1p18_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span1p18_0_3_valid : leaf_adv330B0Span1p18_0_3.Valid model_adv330B0Span1p18_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p18_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B0Span1p18_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span1p18_0_4_valid : leaf_adv330B0Span1p18_0_4.Valid model_adv330B0Span1p18_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p18_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span1p18_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span1p18_0_5_valid : leaf_adv330B0Span1p18_0_5.Valid model_adv330B0Span1p18_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p18_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span1p18_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span1p18_0_6_valid : leaf_adv330B0Span1p18_0_6.Valid model_adv330B0Span1p18_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p18_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv330B0Span1p18_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span1p18_0_7_valid : leaf_adv330B0Span1p18_0_7.Valid model_adv330B0Span1p18_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p18_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span1p18_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span1p18_0_8_valid : leaf_adv330B0Span1p18_0_8.Valid model_adv330B0Span1p18_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p18_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span1p18_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span1p18_0_9_valid : leaf_adv330B0Span1p18_0_9.Valid model_adv330B0Span1p18_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p18_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B0Span1p18_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span1p18_0_10_valid : leaf_adv330B0Span1p18_0_10.Valid model_adv330B0Span1p18_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p18_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv330B0Span1p18_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span1p18_0_11_valid : leaf_adv330B0Span1p18_0_11.Valid model_adv330B0Span1p18_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p18_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span1p18_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span1p18_0_12_valid : leaf_adv330B0Span1p18_0_12.Valid model_adv330B0Span1p18_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p18_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span1p18_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span1p18_0_13_valid : leaf_adv330B0Span1p18_0_13.Valid model_adv330B0Span1p18_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p18_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span1p18_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span1p18_0_14_valid : leaf_adv330B0Span1p18_0_14.Valid model_adv330B0Span1p18_0 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p18_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true true) leaf_adv330B0Span1p18_0_14 (by decide +kernel)

private theorem valid_adv330B0Span1p18_0 : tree_adv330B0Span1p18_0.Valid model_adv330B0Span1p18_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span1p18_0_0_valid,leaf_adv330B0Span1p18_0_1_valid⟩,leaf_adv330B0Span1p18_0_2_valid⟩,leaf_adv330B0Span1p18_0_3_valid⟩,leaf_adv330B0Span1p18_0_4_valid⟩,leaf_adv330B0Span1p18_0_5_valid⟩,leaf_adv330B0Span1p18_0_6_valid⟩,leaf_adv330B0Span1p18_0_7_valid⟩,leaf_adv330B0Span1p18_0_8_valid⟩,leaf_adv330B0Span1p18_0_9_valid⟩,leaf_adv330B0Span1p18_0_10_valid⟩,leaf_adv330B0Span1p18_0_11_valid⟩,⟨⟨leaf_adv330B0Span1p18_0_12_valid,leaf_adv330B0Span1p18_0_13_valid⟩,leaf_adv330B0Span1p18_0_14_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span1p18_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span1p18_0.orders model_adv330B0Span1p18_0.signs := by
    simpa only [model_adv330B0Span1p18_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span1p18_0.orders model_adv330B0Span1p18_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span1p18_0.orders model_adv330B0Span1p18_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span1p18_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span1p18_0_0_valid
    · exact cap_adv330B0Span1p18_0_1_valid
    · exact cap_adv330B0Span1p18_0_2_valid
    · exact cap_adv330B0Span1p18_0_3_valid
    · exact cap_adv330B0Span1p18_0_4_valid
    · exact cap_adv330B0Span1p18_0_5_valid
    · exact cap_adv330B0Span1p18_0_6_valid
    · exact cap_adv330B0Span1p18_0_7_valid
    · exact cap_adv330B0Span1p18_0_8_valid
    · exact cap_adv330B0Span1p18_0_9_valid
    · exact cap_adv330B0Span1p18_0_10_valid
    · exact cap_adv330B0Span1p18_0_11_valid
  have hExtra : model_adv330B0Span1p18_0.extra.eval (chartPoint p X)≤model_adv330B0Span1p18_0.extra.bound := by
    simp only [model_adv330B0Span1p18_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span1p18_0.signs i (model_adv330B0Span1p18_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span1p18_0 p (33/10 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridAdverse375BLower330B0Span1N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span1N64,support_adv330B0Span1p18_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span1p18_0 valid_adv330B0Span1p18_0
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
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span1p18_0 p ha hb X h

#print axioms solution
