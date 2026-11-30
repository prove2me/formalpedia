-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p49
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:37:55.662411+00:00
-- url     : https://prove2.me/submissions/96670bd7-e30a-4d6e-aeb6-4287d8a7f24a

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B3Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219431470762, 10219431470765), (10440217495370, 10440217495373), (10662345721351, 10662345721354),
  (10885804092135, 10885804092138), (11110580835706, 11110580835709), (11336664453846, 11336664453849), (11564043711935, 11564043711938),
  (11792707629269, 11792707629272), (12022645469865, 12022645469868), (12253846733720, 12253846733723), (12486301148492, 12486301148495),
  (12719998661592, 12719998661595), (12954929432642, 12954929432645), (13191083826289, 13191083826292), (13428452405353, 13428452405356),
  (13667025924289, 13667025924292), (13906795322944, 13906795322947), (14147751720584, 14147751720587), (14389886410197, 14389886410200),
  (14633190853036, 14633190853039), (14877656673397, 14877656673400), (15123275653618, 15123275653621), (15370039729293, 15370039729296),
  (15617940984678, 15617940984681), (15866971648290, 15866971648293), (16117124088681, 16117124088684), (16368390810385, 16368390810388),
  (16620764450022, 16620764450025), (16874237772560, 16874237772563), (17128803667715, 17128803667718), (17384455146494, 17384455146497),
  (17641185337869, 17641185337872), (17898987485575, 17898987485578), (18157854945027, 18157854945030), (18417781180351, 18417781180354),
  (18678759761523, 18678759761526), (18940784361609, 18940784361612), (19203848754111, 19203848754114), (19467946810396, 19467946810399),
  (19733072497223, 19733072497226), (19999219874355, 19999219874358), (20266383092248, 20266383092251), (20534556389827, 20534556389830),
  (20803734092326, 20803734092329), (21073910609211, 21073910609214), (21345080432165, 21345080432168), (21617238133141, 21617238133144),
  (21890378362481, 21890378362484), (22164495847087, 22164495847090), (22439585388662, 22439585388665), (22715641861999, 22715641862002),
  (22992660213324, 22992660213327), (23270635458695, 23270635458698), (23549562682443, 23549562682446), (23829437035671, 23829437035674),
  (24110253734788, 24110253734791), (24392008060092, 24392008060095), (24674695354398, 24674695354401), (24958311021700, 24958311021703),
  (25242850525876, 25242850525879), (25528309389434, 25528309389437), (25814683192285, 25814683192288), (26101967570560, 26101967570563),
  (26390158215456, 26390158215459)
]

def supportGridAdverse375BLower330B3Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B3Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B3Span2N64 : supportGridAdverse375BLower330B3Span2N64.Valid (7/5:ℚ) (7/5:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_Hlawka330_advB3Span2Cap64p49_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p49_0_0_valid : cap_Hlawka330_advB3Span2Cap64p49_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p49_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p49_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p49_0_1_valid : cap_Hlawka330_advB3Span2Cap64p49_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p49_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p49_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4895679095981/5000000000000:ℚ),(9313609/100000000:ℚ),(481123/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p49_0_2_valid : cap_Hlawka330_advB3Span2Cap64p49_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p49_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p49_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9791358212597/10000000000000:ℚ),(5111709/100000000:ℚ),(9313609/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p49_0_3_valid : cap_Hlawka330_advB3Span2Cap64p49_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p49_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p49_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p49_0_4_valid : cap_Hlawka330_advB3Span2Cap64p49_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p49_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p49_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p49_0_5_valid : cap_Hlawka330_advB3Span2Cap64p49_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p49_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p49_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p49_0_6_valid : cap_Hlawka330_advB3Span2Cap64p49_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p49_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p49_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p49_0_7_valid : cap_Hlawka330_advB3Span2Cap64p49_0_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p49_0_7) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p49_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p49_0_8_valid : cap_Hlawka330_advB3Span2Cap64p49_0_8.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p49_0_8) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p49_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p49_0_9_valid : cap_Hlawka330_advB3Span2Cap64p49_0_9.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p49_0_9) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p49_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p49_0_10_valid : cap_Hlawka330_advB3Span2Cap64p49_0_10.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p49_0_10) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p49_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p49_0_11_valid : cap_Hlawka330_advB3Span2Cap64p49_0_11.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p49_0_11) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p49_0 : ChartReplay 64 81 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 303163942858512634189932584487338690565531682359441797477758946472768166021922144492002964719471254686576182317934698583474389467125139644832387101996638650928949856074058161554146881823410950942026774750989725784744611386819589261986797781622497907659711298739616776567517379829468167857161507031924165976308115881241822718440139815300320473813342194546315638863223484691736224970071515181456225861597860337156615236607568342922305389874576178482926145106775979034939157884885219483492235294920832864000122316340679481041920943714221282010998617844597672969372311316191582095705965449774008139685240531651170552893212313594374273558319728688599447113347672332874066106051060389862168203115909179523445232242105645258481699013785422671318169223856733471455662874319820753346768843149576784794798265361884834588495468678832556827438075878175778208931930136236502255201307089531804093906782735499234854200358006377456734472494858559333250144914530963448712837084666115083358126946823350396271960943144676333702577808860790071960599302749622572535589229001403757429447996200178834713433028712927603211334619401076356173978923005998603017915854248405188758336121224495666941616788784571854564634320093134279068717776985964511411157118357727838013029815643905215701504963989999656042001014215940656565022497741932111323721223034530230952469089514804868069797329125569805059067261324465727223745952812589461653757518367798428018305954607666664395782475639609857079828240901324995042849755469457974373632392496453779022894405895331503406399424299456733416960630754295212603461681364764717228715021440491294240087305420033769259399311861152804681957993593117668506418275951384218242461932586233070131368651058379206502054723472733229312826587007897112947567415002232942781399683937972146989459677916472784753636636833895766032568564433622890107010974857786433759022403045752153838693542542977971265879667939224856464195471866939960798803673854688726595079059148126786489988100224822979948622005071854543595073832633291040378560401339454486119651586025778347134869324885922318289296902789937577551386392665 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p49_0_0,cap_Hlawka330_advB3Span2Cap64p49_0_1,cap_Hlawka330_advB3Span2Cap64p49_0_2,cap_Hlawka330_advB3Span2Cap64p49_0_3,cap_Hlawka330_advB3Span2Cap64p49_0_4,cap_Hlawka330_advB3Span2Cap64p49_0_5,cap_Hlawka330_advB3Span2Cap64p49_0_6,cap_Hlawka330_advB3Span2Cap64p49_0_7,cap_Hlawka330_advB3Span2Cap64p49_0_8,cap_Hlawka330_advB3Span2Cap64p49_0_9,cap_Hlawka330_advB3Span2Cap64p49_0_10,cap_Hlawka330_advB3Span2Cap64p49_0_11]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p49_0_0 : ReplayLeaf 81 12 := (decodeReplayLeaf 16 3925905682210041321026012016676879366719771534670610180008693435984727692159795808986374454198606000967395804643259135824499683214013497794311698160710168192374363741472652567066785454486693291741756721294147371327835601904239273544729419477647616 (-1130432334876551097/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_0_1 : ReplayLeaf 81 12 := (decodeReplayLeaf 16 3901824747165117429702361668522084192484515425990996998310944139593149262282132926651584762367026284192958429498336019354125529964552624756310246499330541106942170958344121518728999338637061843116023567143101306296586488827731526110923316383416576 (-22469968277011647/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_0_2 : ReplayLeaf 81 12 := (decodeReplayLeaf 16 3841148680988362477554294463717371306455718759406708484154792977394798496386430881636980885019830212104101074645436921890051499863795119393394915695174919970331659095647932366628717682546749680254415387606144305064842020948327865597226055227113728 (-2212054495722199359/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_0_3 : ReplayLeaf 81 12 := (decodeReplayLeaf 16 3619740179000901427273003290529140895534385936633791499698995297716166431190545830570779337329366355422197881383782060167381452354051231225839965591311880143710754921808151462297175835688131071484610453337170771730803355071558762702310041689448578 (-2084548972844884203/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_0_4 : ReplayLeaf 81 12 := (decodeReplayLeaf 16 3786617190111505869968102314254597906028703066665113211726461086645201673843985694899860640649711463684354075205792982145462669969260240088716916259101441028872449447927044183393376979967858257154177826885196427145200981063423909569667281269522693 (-17036333788875879/3906250000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_0_5 : ReplayLeaf 81 12 := (decodeReplayLeaf 16 3825750568659234947525598041250312533041732245399579670223279946141168376399783244814939422204609636496535496859032619775919185796029811579705159367958830072625492264442845386173846438982033774208018365924141089074728369998302297949811297546633477 (-2203186967892444561/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_0_6 : ReplayLeaf 81 12 := (decodeReplayLeaf 16 3915608679062860752408902733348629312914908312763158577193917098932475878628806714797363219094437793953922800399241016699615230511034166377133221031493134737971791922628395926294052161919399494809029219792889944440534516394929470272795185052090629 (-35233356115590261897/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_0_7 : ReplayLeaf 81 12 := (decodeReplayLeaf 16 3918378874402683167396175429706924170221745200058641849060777380405144822042215713444331099495693398775346052658704249601429212924552353955507999775972997842751191298532063335763520477657606912018470527331099504080118664132569679477100706479964425 (-1128265057170948423/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_0_8 : ReplayLeaf 81 12 := (decodeReplayLeaf 16 3920812413154438871071652783232818444820486236961620574144351606106490333190368782491959036963138688274565490896608231656182448472883784740728532265802937383368372728040538465882890785257732566840651488094753189476279046378965055225440536936546565 (-2257931542424481123/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_0_9 : ReplayLeaf 81 12 := (decodeReplayLeaf 16 3825704673966146330339980854722535599972786022667660618622123328155624738321959441742980588892582809629705029083724276744666562351089997191845554957357364055711779275583089625451398735729903584481278064896013832136661626208112872708345293830062336 (-112694925106466736003/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_0_10 : ReplayLeaf 81 12 := (decodeReplayLeaf 16 3850861243089273778777222116747966609946088827455806924716048292075211819605904741482987496093405181151183901379932489878792799394139899122054909642209108669690444034623172367574718734512630072722902494889315227646276788255823112305773844722462849 (-554411944480845249747/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_0_11 : ReplayLeaf 81 12 := (decodeReplayLeaf 16 3884679406679123874232674451452682442081471873637512780967252884148873733569278890414492886155455542192762962310942211331771582425849617648951012338420599064810882636031679084701383251296181628106629675149867647468970833784996149160797981341065344 (-17477524306589087751/3906250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_0_12 : ReplayLeaf 81 12 := (decodeReplayLeaf 16 3539766748820734751490446789984786079074319610469371848433415719497529121515588371359661701825597059778838843959089685165147211121770311746330678907006791367624396232843060153331458798823687184525161012624110566221529330604917567207942449129292043 (-2223663373861433799/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_0_13 : ReplayLeaf 81 12 := (decodeReplayLeaf 16 2216427629507505902993252595023828027173414853039128266876661385660164809606396825364697605092468027376466525554041425857385860834505942714831789657421741340539793233795207370198503668014977258103544056246848103429399937636855067510686881850294539 (-565687066007918551791/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p49_0 : ChartTree 81 12 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 2 true
                (.split 2 false
                  (.leaf leaf_Hlawka330_advB3Span2Cap64p49_0_0)
                  (.leaf leaf_Hlawka330_advB3Span2Cap64p49_0_1))
                (.leaf leaf_Hlawka330_advB3Span2Cap64p49_0_2))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p49_0_3))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p49_0_4))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p49_0_5))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p49_0_6))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p49_0_7))
    (.split 0 false
      (.split 2 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p49_0_8)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p49_0_9)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p49_0_10)))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p49_0_11)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p49_0_12)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p49_0_13))))

private theorem support_Hlawka330_advB3Span2Cap64p49_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p49_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p49_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p49_0_0.Valid model_Hlawka330_advB3Span2Cap64p49_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p49_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p49_0_1.Valid model_Hlawka330_advB3Span2Cap64p49_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p49_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p49_0_2.Valid model_Hlawka330_advB3Span2Cap64p49_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p49_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p49_0_3.Valid model_Hlawka330_advB3Span2Cap64p49_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p49_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p49_0_4.Valid model_Hlawka330_advB3Span2Cap64p49_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p49_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p49_0_5.Valid model_Hlawka330_advB3Span2Cap64p49_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p49_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p49_0_6.Valid model_Hlawka330_advB3Span2Cap64p49_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p49_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p49_0_7.Valid model_Hlawka330_advB3Span2Cap64p49_0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p49_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p49_0_8.Valid model_Hlawka330_advB3Span2Cap64p49_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p49_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p49_0_9.Valid model_Hlawka330_advB3Span2Cap64p49_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p49_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p49_0_10.Valid model_Hlawka330_advB3Span2Cap64p49_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p49_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p49_0_11.Valid model_Hlawka330_advB3Span2Cap64p49_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p49_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p49_0_12.Valid model_Hlawka330_advB3Span2Cap64p49_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p49_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p49_0_13.Valid model_Hlawka330_advB3Span2Cap64p49_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p49_0_13 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p49_0 : tree_Hlawka330_advB3Span2Cap64p49_0.Valid model_Hlawka330_advB3Span2Cap64p49_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p49_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p49_0_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_0_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_0_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_0_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_0_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_0_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_0_7_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p49_0_8_valid,⟨leaf_Hlawka330_advB3Span2Cap64p49_0_9_valid,leaf_Hlawka330_advB3Span2Cap64p49_0_10_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p49_0_11_valid,⟨leaf_Hlawka330_advB3Span2Cap64p49_0_12_valid,leaf_Hlawka330_advB3Span2Cap64p49_0_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p49_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p49_0.orders model_Hlawka330_advB3Span2Cap64p49_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p49_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p49_0.orders model_Hlawka330_advB3Span2Cap64p49_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p49_0.orders model_Hlawka330_advB3Span2Cap64p49_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p49_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_8_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_9_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_10_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_11_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p49_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p49_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p49_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p49_0.signs i (model_Hlawka330_advB3Span2Cap64p49_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p49_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p49_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p49_0 valid_Hlawka330_advB3Span2Cap64p49_0
private def model_Hlawka330_advB3Span2Cap64p49_1 : ChartReplay 64 47 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 10509248429828940466756840376094201645652393974969390493994262458813396053305884532544236081434809878987885459797592804044027911383002035030410132414401178334043998006540207992886274510646446435214004443824619030991891832463612329342300378344973988837629702408223174519466459796151495509886269239490631131786706039903611073191913276433220530033710741625436320450843442121687871822551374847542162086994042346405944893934564114337069135450128183121664469193555226288648891042673386233783010181849964463511742687997725596905788024585526781447093321019351818502353400253559564733833371811737363918200947857456236460667330179874720724250294862836789457751990768062495556614939527609210234570384832634883699917327351845251089226859935119564154549753238291140613318175778677197414709340782442137250155618453708592239425799673692027627406655753441794302700421527676726539201428511331725336417705832268984600077797977921620187338384400654104855949441487049753614544661782730742937901864038580230872350506467778028417454222215225452179716067199705111694411309003759468128610792567852267606087743418906116770436134489672644962065900717855078932317520007955559188036500586775192663130856948950374978866153613354577244172816599162 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p49_0_0,cap_Hlawka330_advB3Span2Cap64p49_0_1,cap_Hlawka330_advB3Span2Cap64p49_0_2,cap_Hlawka330_advB3Span2Cap64p49_0_3,cap_Hlawka330_advB3Span2Cap64p49_0_4,cap_Hlawka330_advB3Span2Cap64p49_0_5,cap_Hlawka330_advB3Span2Cap64p49_0_6,cap_Hlawka330_advB3Span2Cap64p49_0_8,cap_Hlawka330_advB3Span2Cap64p49_0_10,cap_Hlawka330_advB3Span2Cap64p49_0_9,cap_Hlawka330_advB3Span2Cap64p49_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p49_1_0 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3928789207748291141430922029998920082118604689574661810745932898249530630303892817900725365078758877313591575876691909840375240042216727698937395202703253584771469171744068761423537004407318956746160471642172715382436396729165334648552514569339136 (-45250504963842819/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_1_1 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3907361204758123727989229497017609781655066279103059321402550289224315271267892099117356415819872737258702376887562385236989950770805130018580528884454321724522345205122306397102583595900272828699363239776474548035053655973657532917467891308134656 (-562546298854421727/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_1_2 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3880797398073413499886180798728007912968117394683230173527351561493321049060149495803360008198673882019857312614961256850127364583755453324289992324521085206875508036907438191322295229836092362096256942007245772099613648054202562756217318665367682 (-2234887553178800853/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_1_3 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3589859009088901810679148266393919124786427339437967563388951808622763523192270393702879177018828927028076438127469136155940180960920311409020527622256124450605197996382940576937278525757594987021644543266355003390403890628393382501516944697495682 (-2067340918818046803/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_1_4 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3811372506256749620328081807085321720209115580282360981453391055782526379625803774015939348576291182834254525006436724407154661919250000557072338031474331058727442788029766552062967821810630121969154660472881381147757158537066968259874302463373573 (-8573854907303944671/1953125000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_1_5 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3783289590440185571137100549900177709625105705678303637906956180364360343111899372091104853900156611096803277660078646902826087179926075038472671650186823252192232819241940001407380549779745878960135666596928987653012845164312925662940267401867525 (-43574687647768450827/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_1_6 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3925656308889024149520600706552883307228582415879185990225403289068241448193537624872687900556541229513294006138031209348043036566344866285915856901751111786772215717618103269534441470911784500741053971475753600453248373828868908190386383968239877 (-282590127919104400041/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_1_7 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3910135515513104278121602797907490003856025823286057552879056064712685345272981363419863915441854184587350980122996803870548993172427857240698163604035344653991537478551057938861474135381118467154063289118733319946245995891984642939422273701023872 (-112589142858978557601/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_1_8 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3909559357391012668529510336129462025932788374079963462508171971944904983925929566631643624882306438993868733723145576544691604117747899017271275512940334084700378660433469230983800082795672608160812664675589482698397260260774226207473240548360322 (-1125725543558501247/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p49_1 : ChartTree 47 11 :=
  .split 2 true
    (.split 0 false
      (.split 2 false
        (.split 1 true
          (.split 1 false
            (.split 0 true
              (.split 2 true
                (.split 2 false
                  (.leaf leaf_Hlawka330_advB3Span2Cap64p49_1_0)
                  (.leaf leaf_Hlawka330_advB3Span2Cap64p49_1_1))
                (.leaf leaf_Hlawka330_advB3Span2Cap64p49_1_2))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p49_1_3))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p49_1_4))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p49_1_5))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p49_1_6))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p49_1_7))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p49_1_8)

private theorem support_Hlawka330_advB3Span2Cap64p49_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p49_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p49_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p49_1_0.Valid model_Hlawka330_advB3Span2Cap64p49_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p49_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p49_1_1.Valid model_Hlawka330_advB3Span2Cap64p49_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p49_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p49_1_2.Valid model_Hlawka330_advB3Span2Cap64p49_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p49_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p49_1_3.Valid model_Hlawka330_advB3Span2Cap64p49_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p49_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p49_1_4.Valid model_Hlawka330_advB3Span2Cap64p49_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p49_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p49_1_5.Valid model_Hlawka330_advB3Span2Cap64p49_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p49_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p49_1_6.Valid model_Hlawka330_advB3Span2Cap64p49_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p49_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p49_1_7.Valid model_Hlawka330_advB3Span2Cap64p49_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p49_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_1_8_valid : leaf_Hlawka330_advB3Span2Cap64p49_1_8.Valid model_Hlawka330_advB3Span2Cap64p49_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p49_1_8 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p49_1 : tree_Hlawka330_advB3Span2Cap64p49_1.Valid model_Hlawka330_advB3Span2Cap64p49_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p49_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p49_1_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_1_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_1_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_1_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_1_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_1_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_1_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_1_8_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p49_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p49_1.orders model_Hlawka330_advB3Span2Cap64p49_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p49_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p49_1.orders model_Hlawka330_advB3Span2Cap64p49_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p49_1.orders model_Hlawka330_advB3Span2Cap64p49_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p49_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_8_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_10_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_9_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p49_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p49_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p49_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p49_1.signs i (model_Hlawka330_advB3Span2Cap64p49_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p49_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p49_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p49_1 valid_Hlawka330_advB3Span2Cap64p49_1
private def model_Hlawka330_advB3Span2Cap64p49_2 : ChartReplay 64 17 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 65777108426138420222033148521521202229485712192717054347927774813753116495316393453773195008026957657324359595664744071892269283081243449021809065926001172871020950736531701306920426223955708847139441356998535397458603217328480876647447455099532364668882246293065908277803547776283071248257180695528028799886586990979224831116188869689110178687473396757733886068586338960013513155593112862302907711421451110007478566211407211386359042723752 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p49_0_0,cap_Hlawka330_advB3Span2Cap64p49_0_4,cap_Hlawka330_advB3Span2Cap64p49_0_9,cap_Hlawka330_advB3Span2Cap64p49_0_6,cap_Hlawka330_advB3Span2Cap64p49_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p49_2_0 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 3921312722612356552838217632818523013506113563104077659417076375976517917979434789101150350022890317317580558608997728946435558222013826647316709504272565828642037526226836595169476790299731270902987992190920199685514357810866016942234293897785474 (-18065757508481673/4000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_2_1 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 3453049351355789684967989731990099145960834762743769199588082981051090128735850586997458860548285368661605921336304895834563054999505314176071399789562795024416537015549353533207886732769795339093685390236105072469076227091776940133775840000860290 (-1988554461013017309/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_2_2 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 3560316970223449359259325835339363386020247267329048643169739032772747395351920906855123917081630620863740962019144653613566479360611799500247344778078971061781989686631959658559120430441547789273673023642789063798848555113540814995651788275818624 (-1025164057062247101/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_2_3 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 3766745282895749145424767613383674954584568864857609912955116143155804015028534031144351683159782724728177182409209060860706889385447686561817282325260660382809000132855136990789887298256425950529071734922767701760802321753543674738752125357711492 (-2169206802883104837/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_2_4 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 3719800794284666961166204543952486940846458189048721081744996441314764445853199090662596087470314910407716796509301934853915291286022308943520672773443439082408942980063627687352441074275273415821103499106065060342314119666852660500160031438475398 (-267771525922297347/62500000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p49_2 : ChartTree 17 5 :=
  .split 1 true
    (.split 1 false
      (.split 0 false
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p49_2_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p49_2_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p49_2_2))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p49_2_3))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p49_2_4)

private theorem support_Hlawka330_advB3Span2Cap64p49_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p49_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p49_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p49_2_0.Valid model_Hlawka330_advB3Span2Cap64p49_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p49_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p49_2_1.Valid model_Hlawka330_advB3Span2Cap64p49_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p49_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p49_2_2.Valid model_Hlawka330_advB3Span2Cap64p49_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p49_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p49_2_3.Valid model_Hlawka330_advB3Span2Cap64p49_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p49_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p49_2_4.Valid model_Hlawka330_advB3Span2Cap64p49_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p49_2_4 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p49_2 : tree_Hlawka330_advB3Span2Cap64p49_2.Valid model_Hlawka330_advB3Span2Cap64p49_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p49_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p49_2_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_2_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_2_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_2_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p49_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p49_2.orders model_Hlawka330_advB3Span2Cap64p49_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p49_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p49_2.orders model_Hlawka330_advB3Span2Cap64p49_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p49_2.orders model_Hlawka330_advB3Span2Cap64p49_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p49_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_9_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_8_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p49_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p49_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p49_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p49_2.signs i (model_Hlawka330_advB3Span2Cap64p49_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p49_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p49_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p49_2 valid_Hlawka330_advB3Span2Cap64p49_2
private def model_Hlawka330_advB3Span2Cap64p49_3 : ChartReplay 64 22 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 180704037501606290661944057864464981098301273653108883003848189870531466100958567940327259185199467775492954320781133042475916493136175831777413400061104748930632501245892250435623408767533026923639641210506665305266555006885770221719094369885555809143592436338701579085257405565345850279254477564413090824082612144991247059397893969698474679522442964427143531670508299362983495073270524849994872646085551897550284420171977524715992707530163052500934322224460268157950496849568747190756626175564951397430332789860320427215646845089430367110556124848668387111570895939424 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p49_0_5,cap_Hlawka330_advB3Span2Cap64p49_0_0,cap_Hlawka330_advB3Span2Cap64p49_0_4,cap_Hlawka330_advB3Span2Cap64p49_0_9,cap_Hlawka330_advB3Span2Cap64p49_0_6,cap_Hlawka330_advB3Span2Cap64p49_0_7,cap_Hlawka330_advB3Span2Cap64p49_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p49_3_0 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 3929984084678345786387953235881972933256107840755783050851260152597713880833437207578244561370955839896379281998261827395314676110931457121191488845247862009271143082366398823216475636258913575503281413796459045437618781940307085636805573804523776 (-45264266648105997/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_3_1 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 3514092861593499959206977572154513749836425444536189822973686409720662380501257876971923506722692254883414061884773388510102794131301656708647773183864728435023892483539718643178054518902055543100237302800751647584521855011726215193306273313890432 (-80948337497427339/20000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_3_2 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 3578389347044131989581564441537092543816207342480578706376083172194152720078914663507493254671250208900777751120339362371577308565686057694552256064679163878171118213603750036948448697399271314652723717851002906223331219556519108412436546920464512 (-128795984937761202483/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_3_3 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 3792180866747803410160800178338392985783714419076934994974427142505031639372304842848219115541422633385235154430326386520563080222015662777404366846971715230688793904879981493959368955753930253748686514575768906369154546946279307300502058314379398 (-1091927365635455439/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_3_4 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 3656824028706186117581902513385869276112002656406482411305942346291883262589262987631207522494130112670368804491722631093963925446178393117530637133732088124484687624425027147172157960229894012919904777994034050400757180274229765137600286789902464 (-526476243846009621/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_3_5 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 3643571662584014093009468646683934921572307778817648086462674327811367811230184874470862870552699869036256552778650618605713960259084894259164176066944795453409102658728676619518859666049173901079342697958710640864051762502209858585518331634704518 (-65571035698443039579/15625000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p49_3 : ChartTree 22 7 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 0 false
          (.split 2 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p49_3_0)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p49_3_1))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p49_3_2))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p49_3_3))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p49_3_4))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p49_3_5)

private theorem support_Hlawka330_advB3Span2Cap64p49_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p49_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p49_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p49_3_0.Valid model_Hlawka330_advB3Span2Cap64p49_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p49_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_3_1_valid : leaf_Hlawka330_advB3Span2Cap64p49_3_1.Valid model_Hlawka330_advB3Span2Cap64p49_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p49_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_3_2_valid : leaf_Hlawka330_advB3Span2Cap64p49_3_2.Valid model_Hlawka330_advB3Span2Cap64p49_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p49_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_3_3_valid : leaf_Hlawka330_advB3Span2Cap64p49_3_3.Valid model_Hlawka330_advB3Span2Cap64p49_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p49_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_3_4_valid : leaf_Hlawka330_advB3Span2Cap64p49_3_4.Valid model_Hlawka330_advB3Span2Cap64p49_3 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p49_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_3_5_valid : leaf_Hlawka330_advB3Span2Cap64p49_3_5.Valid model_Hlawka330_advB3Span2Cap64p49_3 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p49_3_5 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p49_3 : tree_Hlawka330_advB3Span2Cap64p49_3.Valid model_Hlawka330_advB3Span2Cap64p49_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p49_3_0_valid,leaf_Hlawka330_advB3Span2Cap64p49_3_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_3_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_3_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_3_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_3_5_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p49_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p49_3.orders model_Hlawka330_advB3Span2Cap64p49_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p49_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p49_3.orders model_Hlawka330_advB3Span2Cap64p49_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p49_3.orders model_Hlawka330_advB3Span2Cap64p49_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p49_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_9_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_8_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p49_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p49_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p49_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p49_3.signs i (model_Hlawka330_advB3Span2Cap64p49_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p49_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p49_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p49_3 valid_Hlawka330_advB3Span2Cap64p49_3
private def cap_Hlawka330_advB3Span2Cap64p49_4_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p49_4_2_valid : cap_Hlawka330_advB3Span2Cap64p49_4_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p49_4_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p49_4 : ChartReplay 64 46 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 155756179029725996308162996340207847014935256428803682713973790789919816227910962005993208215708018904144973725710444535335878636731376988820071381886245398786364761351543175104126597461351572254322532166216044421796533903944845688056146353386641863011892607251324055676684155677904536779505568829729648317682476131146102009915945486796552828467549502756315371094520094923732472362136735104009226910547329545869231078283637758387880096850629515122385967580269977550121316200045713439338865770905871010014910070013633679576262594825691352993830208151056833790909208607492918447112199733088984413355165899615076373141679996420182771395266422851371145670933100697964378868546770409042166010544284110934042367608735675449668832228840738911128508202984819802075323739257367085224814680338155563082160955084519283715709528547221002499923919636954444106862385359848329455612556044220533984247927153350277090540442862643767375099311918425480361596642855732736868413313388954845361735348340413142959516573341200053812512962185627969037560971477849489872570647085719182388636921265195277365112772246715055449016321642414095642667339814484411614212299825908577107195035072488082643493154092982459112054 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p49_0_0,cap_Hlawka330_advB3Span2Cap64p49_0_1,cap_Hlawka330_advB3Span2Cap64p49_4_2,cap_Hlawka330_advB3Span2Cap64p49_0_2,cap_Hlawka330_advB3Span2Cap64p49_0_3,cap_Hlawka330_advB3Span2Cap64p49_0_6,cap_Hlawka330_advB3Span2Cap64p49_0_8,cap_Hlawka330_advB3Span2Cap64p49_0_10,cap_Hlawka330_advB3Span2Cap64p49_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p49_4_0 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3927476494500680517361278034146818395531290422264722583855930981131801622419263005692387625548702210681074181442460369117017746966431976579290231390618502280337084858430350226235204485071098438598888715182318450595483858864784196528895940079665280 (-4523538531657711/1000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_4_1 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3892058293963184022469027424104666816988796138169910708674915941949605740920953821130738700125054924668510638559736435179567550365399350052943411946371692162575107558906777905650426809216382436452909186463754606421910349865160054137150407468736640 (-560343123472360323/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_4_2 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3828478802392606756266355095819698338171645332740820849881833449611863778896437020409425734174618171584321704338529008381822310025859525358283274053140959985335096941095600597616136632152775602011538860903594046432898083481975284894993099007021184 (-2204758119256769553/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_4_3 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3873122148804129771147502738648454691241968243678336047740999615276432323799063159387828558729088670071257244436529197067998443026762253333741301613926295613146305642333738269857922987981789279544546945146711108086320716144531762487463457574559874 (-2230467463493555499/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_4_4 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3669322700821992215136319038779913026150241297733005571134919637315853415220971888186984707898092617096297955589752657215388788646293332601529157152274318564945085553969664526317797826967508700396385745289275596204587986301699874905945482399404160 (-66034460148691173/15625000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_4_5 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3316717212015637964923280072859945343536842600730761558564514708959256884482117719454965590617707578099775082189699667879647857353479930398057465683138976009329171127633452185085436327915722384533217498929561561454198691276497123129631409037684866 (-1910043044177649831/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_4_6 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3799502268454310895284110621894333936379897217776193032972532743423849980890964602858423526029452920204482275856179820212866050565340276643955711549910571608610624437934225056427090208527066568406124797698423853110655872367261534678798903489077378 (-2188070991180767127/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_4_7 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3864280674229307043955309458946571631044520459311472227218614910397024733865953410917356025002865704800281633614077096846122520209572364839993813764714067975547281607811733206929701628397176145408544690592716138090220521030766256051706824006406274 (-44507516762661759/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_4_8 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3845608097968870809450921336737828589841938525067719663912670958115333338927701575711568766731509482367766914160841497066767914019501677298853456706097861519351170968773820106535535714946892995354186191885095911161366719825331281980680283694440578 (-221462263994160483/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p49_4_9 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3856932704652792936528518365225518988788263936258233415186072137976680967388834703348105186432167097887796912553264215931034822332088044232898883589457516685443813153517918095647543188223838271539981052669417736906081606947841386066430253234188418 (-1110572115174942777/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p49_4 : ChartTree 46 9 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 true
                  (.split 1 false
                    (.leaf leaf_Hlawka330_advB3Span2Cap64p49_4_0)
                    (.leaf leaf_Hlawka330_advB3Span2Cap64p49_4_1))
                  (.leaf leaf_Hlawka330_advB3Span2Cap64p49_4_2))
                (.leaf leaf_Hlawka330_advB3Span2Cap64p49_4_3))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p49_4_4))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p49_4_5))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p49_4_6))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p49_4_7))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p49_4_8))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p49_4_9)

private theorem support_Hlawka330_advB3Span2Cap64p49_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p49_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p49_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p49_4_0.Valid model_Hlawka330_advB3Span2Cap64p49_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p49_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_4_1_valid : leaf_Hlawka330_advB3Span2Cap64p49_4_1.Valid model_Hlawka330_advB3Span2Cap64p49_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p49_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_4_2_valid : leaf_Hlawka330_advB3Span2Cap64p49_4_2.Valid model_Hlawka330_advB3Span2Cap64p49_4 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_4) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p49_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_4_3_valid : leaf_Hlawka330_advB3Span2Cap64p49_4_3.Valid model_Hlawka330_advB3Span2Cap64p49_4 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p49_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_4_4_valid : leaf_Hlawka330_advB3Span2Cap64p49_4_4.Valid model_Hlawka330_advB3Span2Cap64p49_4 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p49_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_4_5_valid : leaf_Hlawka330_advB3Span2Cap64p49_4_5.Valid model_Hlawka330_advB3Span2Cap64p49_4 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p49_4_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_4_6_valid : leaf_Hlawka330_advB3Span2Cap64p49_4_6.Valid model_Hlawka330_advB3Span2Cap64p49_4 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p49_4_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_4_7_valid : leaf_Hlawka330_advB3Span2Cap64p49_4_7.Valid model_Hlawka330_advB3Span2Cap64p49_4 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p49_4_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_4_8_valid : leaf_Hlawka330_advB3Span2Cap64p49_4_8.Valid model_Hlawka330_advB3Span2Cap64p49_4 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p49_4_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p49_4_9_valid : leaf_Hlawka330_advB3Span2Cap64p49_4_9.Valid model_Hlawka330_advB3Span2Cap64p49_4 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p49_4) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p49_4_9 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p49_4 : tree_Hlawka330_advB3Span2Cap64p49_4.Valid model_Hlawka330_advB3Span2Cap64p49_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p49_4_0_valid,leaf_Hlawka330_advB3Span2Cap64p49_4_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_4_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_4_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_4_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_4_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_4_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_4_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_4_8_valid⟩,leaf_Hlawka330_advB3Span2Cap64p49_4_9_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p49_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p49_4.orders model_Hlawka330_advB3Span2Cap64p49_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p49_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p49_4.orders model_Hlawka330_advB3Span2Cap64p49_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p49_4.orders model_Hlawka330_advB3Span2Cap64p49_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p49_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_4_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_8_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_10_valid
    · exact cap_Hlawka330_advB3Span2Cap64p49_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p49_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p49_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p49_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p49_4.signs i (model_Hlawka330_advB3Span2Cap64p49_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p49_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p49_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p49_4 valid_Hlawka330_advB3Span2Cap64p49_4
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p49_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p49_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p49_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p49_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p49_4 p ha hb X h

#print axioms solution
