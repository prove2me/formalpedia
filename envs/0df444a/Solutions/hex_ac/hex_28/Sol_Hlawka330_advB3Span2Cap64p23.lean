-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p23
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:07:30.630891+00:00
-- url     : https://prove2.me/submissions/1dfd4b93-4b99-44e1-ae99-a142b3639534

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
private def cap_Hlawka330_advB3Span2Cap64p23_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p23_0_0_valid : cap_Hlawka330_advB3Span2Cap64p23_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p23_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p23_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p23_0_1_valid : cap_Hlawka330_advB3Span2Cap64p23_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p23_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p23_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p23_0_2_valid : cap_Hlawka330_advB3Span2Cap64p23_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p23_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p23_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p23_0_3_valid : cap_Hlawka330_advB3Span2Cap64p23_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p23_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p23_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p23_0_4_valid : cap_Hlawka330_advB3Span2Cap64p23_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p23_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p23_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p23_0_5_valid : cap_Hlawka330_advB3Span2Cap64p23_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p23_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p23_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3641922310739/5000000000000:ℚ),(26596373/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p23_0_6_valid : cap_Hlawka330_advB3Span2Cap64p23_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p23_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1853238709889/5000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1853238709889/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p23_0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2911807585739/5000000000000:ℚ),(4882503/10000000:ℚ),(2098269/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p23_0_7_valid : cap_Hlawka330_advB3Span2Cap64p23_0_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p23_0_7) (p:=(69/20:ℚ)) (caps:=![⟨(1853238709889/5000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1853238709889/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p23_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p23_0_8_valid : cap_Hlawka330_advB3Span2Cap64p23_0_8.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p23_0_8) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p23_0 : ChartReplay 64 74 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 28646264626327147425287666165667825714572160706678686778543941799247333488164358469787967681747300372024028482372019782718043883053819078410361642685366742259408960040601172708603930417411217172484649777442646510500451734982953182970175865988808899053059814350189376882982441195017621792931785026645379011631189869838416186813649532592161794012434246851729530627273297891760769986354669009449479289795103634401246640236999448539128648785000489042362325772650607428370757586560139955056815714528378130114925988527113334048537574980191403288269483796601077970869660563832092238981218014367103688221292788162482361494700646666427694567732404290763964452602772202103883567555938256225456266660244932155325440118329564599760931865642099574237626238014826877294385179164377592401382517595708888771640495860849068758022556844240874539582912166598442635393485397213732979332523227595475269555064299235056492297495233143669205427204246968050466025587680337195840834008403560858522256909771826161022553054044117497527443002619350694628762656521685881247403764903649991358222340514729263439450963773038886119569320017464565035863794342540327216993014767811881306622526286171808217766833473242183598141281722596379611366989747557575160776932982080258036325977068582226784816645994688523156966428350646275553836513249995819350620691834462236330619562632810725715182610656935849544157071081949519255352337842929778169342999039043672333385224370577877746181523869024507996111614401164815512796181532132975003472163830126960663211137411807137985481622892976959443324078347791124808044664989649028342663689724036511858047393433004733499655977534136434807927195340918769395783730103506481656350072701893833072809050583733217023476275654111408424997314175977217643570419949078107434672927247943736210611772168645650534823804022841312884397534032941459194861515778706121737264333301922372060845566889813111457889833303988767762503497885 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p23_0_0,cap_Hlawka330_advB3Span2Cap64p23_0_1,cap_Hlawka330_advB3Span2Cap64p23_0_2,cap_Hlawka330_advB3Span2Cap64p23_0_3,cap_Hlawka330_advB3Span2Cap64p23_0_4,cap_Hlawka330_advB3Span2Cap64p23_0_5,cap_Hlawka330_advB3Span2Cap64p23_0_6,cap_Hlawka330_advB3Span2Cap64p23_0_7,cap_Hlawka330_advB3Span2Cap64p23_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p23_0_0 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 92434699621093062428391302662399724633266590466424257000212394328699972025250706236715684867799755526905450469935827988163627110408763264238883305049225877805288261405940777441655375787102407205330055125106178921745487207394067987714494149132544 (-137184656637114816813/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_0_1 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 765344955772194157085084085908574320955597728431096801982471790737833848484484773233464787565729841361858955180884361031082655995204877886168156090039844594558730392242755307008018959178511424599861420386946593233108567501426090008701604890267905 (-2243732342904235370673/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_0_2 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 1645007522375012579842474622597706182145336866000223404241883269273627142746012103832125440407054491945067852196764808023411649648362824793354230314826442284673472049942354865294154857084412486195428696018772405312676937751201608829894148785930496 (-2252490390528850989/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_0_3 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 1054255330679581180683775483781407133218561068534163845289417305445413192309356041709248690132829328173287500849458865860034821030991561262897531608503780924032926129714276300446540172316476304357332524593469111386358132134113883091386537986539777 (-140973120270846831039/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_0_4 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 490130474134492313914585736015688034871839634133095989506460573892738514291864604246265574128381438271867640527097770610167319589831496198238089554908385877930885027605913971912405018356088699624163646251487563936021770217281303667250212409839874 (-45078380824672178739/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_0_5 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 3286255586237869699885325504682730926557807771643130345786004891056148931629630318877445209151031030019227635930319647054986973416472282446604271223420876313891309160648379008318479248063209421913391472755155350107782262625291748649647568315187456 (-2231542353071024367/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_0_6 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 1438497083728076532721618487104484216531130521903242914802035422598658020081787572156086646524928580798844712554499053778444347990342671433425072248295842903695662699161568819786085564696767825260951458496662271265706040984985846360696135051346177 (-225822455167195718949/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_0_7 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 433874988963559675084715039662793994116803867832771544847837442000508581079269175619645617530421429470454498686801697722444481149628859231391807117396235816066463347030803115598312079327880314083766875231673942281522939934643707162286277789216897 (-1131606632186436863367/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_0_8 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 1562487093010006024306340100764990223410924385209383052319518461776463142783369077518627815708671166954351126893483609672854134806601858229449559469216397453911753230308526385679161397905687255175913406620974428344596222132016981362524119469359364 (-7050078909194805813/1562500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_0_9 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 696006904424746066684681812155252330023491024149108830555282777573767415604873011572266539100383831805095592242239453620540024136537114456081323752635566605993292313827201011356871638416880967104154630071127055095624041695150751995731973103718662 (-279779477026730561001/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_0_10 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 1057968138419057516498225056754384103043277408099696159133089908537962157921531086234663543854407745047590554798634620389178747581513236628425385232798115426035962612990529112934749211017880736946870076908487612559306043267582192897473239615095047 (-139937964517470357909/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_0_11 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 1238130725489341889298505776713105915006427772414039934964840242061785473672103323249427263956867046832253021719507358285768043583122583149197062096773574118797077714865682351349568479839228582275292768512126698883483087476465327951161869008376068 (-44861436068494241631/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_0_12 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 269155601460618895776950546203814017989634247099604203013692264485401071711913924851070889641578786705855091936626696513147482066552245810389167644113791901528253817095868753738083887862770084893273158774491840085522579616984808557880041587789953 (-4491544349514387/1000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_0_13 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 174463076405429486985135397729126557435985449276593732893342625857730360437005376611336955819380266302584476811754134402696242533489891753269746731028955461161841029892279899005245614319800646833214388005898182464721476214894874709348795539362056 (-1124807693822641426113/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_0_14 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 1407997950369123511870928943475052552659611722862587641534347196708493780156596539291932775784890625591635493349163793084686397736491867590581033883980458977803740010336024159252096846209457399576573026159398218878892001168892691848748559972221058 (-1105552945899573611901/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_0_15 : ReplayLeaf 74 9 := (decodeReplayLeaf 11 1171789016789530899533885249812833619922731981524408206791589492003595942166013277790292185052810335987956864690277427785038825709159069841577530442848926466975825101060 (-8779726794263427387/1953125000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p23_0 : ChartTree 74 9 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p23_0_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p23_0_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p23_0_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p23_0_3)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_0_4)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p23_0_5)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p23_0_6))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_0_7)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p23_0_8)
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p23_0_9)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p23_0_10))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p23_0_11))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p23_0_12))))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_0_13)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p23_0_14)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p23_0_15))))

private theorem support_Hlawka330_advB3Span2Cap64p23_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p23_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p23_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p23_0_0.Valid model_Hlawka330_advB3Span2Cap64p23_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p23_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p23_0_1.Valid model_Hlawka330_advB3Span2Cap64p23_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p23_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p23_0_2.Valid model_Hlawka330_advB3Span2Cap64p23_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p23_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p23_0_3.Valid model_Hlawka330_advB3Span2Cap64p23_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p23_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p23_0_4.Valid model_Hlawka330_advB3Span2Cap64p23_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p23_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p23_0_5.Valid model_Hlawka330_advB3Span2Cap64p23_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p23_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p23_0_6.Valid model_Hlawka330_advB3Span2Cap64p23_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p23_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p23_0_7.Valid model_Hlawka330_advB3Span2Cap64p23_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p23_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p23_0_8.Valid model_Hlawka330_advB3Span2Cap64p23_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p23_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p23_0_9.Valid model_Hlawka330_advB3Span2Cap64p23_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p23_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p23_0_10.Valid model_Hlawka330_advB3Span2Cap64p23_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p23_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p23_0_11.Valid model_Hlawka330_advB3Span2Cap64p23_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p23_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p23_0_12.Valid model_Hlawka330_advB3Span2Cap64p23_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p23_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p23_0_13.Valid model_Hlawka330_advB3Span2Cap64p23_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p23_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_0_14_valid : leaf_Hlawka330_advB3Span2Cap64p23_0_14.Valid model_Hlawka330_advB3Span2Cap64p23_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p23_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_0_15_valid : leaf_Hlawka330_advB3Span2Cap64p23_0_15.Valid model_Hlawka330_advB3Span2Cap64p23_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p23_0_15 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p23_0 : tree_Hlawka330_advB3Span2Cap64p23_0.Valid model_Hlawka330_advB3Span2Cap64p23_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p23_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p23_0_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p23_0_2_valid,leaf_Hlawka330_advB3Span2Cap64p23_0_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p23_0_4_valid,⟨leaf_Hlawka330_advB3Span2Cap64p23_0_5_valid,leaf_Hlawka330_advB3Span2Cap64p23_0_6_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p23_0_7_valid,⟨leaf_Hlawka330_advB3Span2Cap64p23_0_8_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p23_0_9_valid,leaf_Hlawka330_advB3Span2Cap64p23_0_10_valid⟩,leaf_Hlawka330_advB3Span2Cap64p23_0_11_valid⟩,leaf_Hlawka330_advB3Span2Cap64p23_0_12_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p23_0_13_valid,⟨leaf_Hlawka330_advB3Span2Cap64p23_0_14_valid,leaf_Hlawka330_advB3Span2Cap64p23_0_15_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p23_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p23_0.orders model_Hlawka330_advB3Span2Cap64p23_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p23_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p23_0.orders model_Hlawka330_advB3Span2Cap64p23_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p23_0.orders model_Hlawka330_advB3Span2Cap64p23_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p23_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_8_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p23_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p23_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p23_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p23_0.signs i (model_Hlawka330_advB3Span2Cap64p23_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p23_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p23_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p23_0 valid_Hlawka330_advB3Span2Cap64p23_0
private def cap_Hlawka330_advB3Span2Cap64p23_1_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p23_1_9_valid : cap_Hlawka330_advB3Span2Cap64p23_1_9.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p23_1_9) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p23_1_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p23_1_10_valid : cap_Hlawka330_advB3Span2Cap64p23_1_10.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p23_1_10) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p23_1 : ChartReplay 64 88 11 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 7898993658350997889035707273837753644390123256000965752378521766856693288819792415929740541794866320166782845949614691343126813835956128684987155781789079523391045700915761021301463368440110565480848395948381043042684662312469366493481599180844961098927401181339518673818657011226463297158891824748566600712171365674904414911344846786829763821234087661507423486318732773761827851359456393361009584696191485232264929010581671970000983952886477681685082113686473718733367290716802679766530174120276152205970304814002762193704618337664413987153635340024970655364574954844844258375081505775368309432399149437749673002308213993772171726314996866146071414582031380361726917471301659184795676616893938128877184932643953842111675312389430026803798378032002859734866676005474343540778579545338742239661589160021575663285775691647468817568857594997459079143638177316223272168013981060975243247078948351915328474957960820025698538510541816708608554364167217158870204043689840038051086442617630804290861636055094502964786853099194844868867271557437067106479424140637303587424141205320172071518926072297520613672810375027625776750092720331461904106599423324340820658548869110272936784586647730774417245565276784975369228536812343343064264731127197958121209643090863692570525652395969761986338465517053566365058532687279415615441255501248049092248797282937736948582596830916450478940622823875434537086171446397551669787594830477156261723601864748865224210308499589995387342010527399450678517304136585310905588086540281638425535531248794110781161103452730975622939390360613234598988686184422288016275680468214515775829412199710421936809356012554481503374650776323082218155177487535472888944878625647236746800321455385703166852858513486196313658433915315104847683657079853787940051502211837795384402104754336185176866773667715258834682458151736008592079496293391891182512080669356590678052803170802502591827571430147036241574098526886213043915961342638172471295013254153272571948340922569554085579569838881996371341910113769650112965200223550777966474423904255710499832400188780219852996673267460275328600971151406762318236660415381477331347080765300455643023959898989540408365525295677530866666482013502938759494389856142950300382154454113917915276716919164535369597212187504924209125509393477 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p23_0_0,cap_Hlawka330_advB3Span2Cap64p23_0_1,cap_Hlawka330_advB3Span2Cap64p23_0_5,cap_Hlawka330_advB3Span2Cap64p23_0_3,cap_Hlawka330_advB3Span2Cap64p23_0_2,cap_Hlawka330_advB3Span2Cap64p23_0_4,cap_Hlawka330_advB3Span2Cap64p23_0_6,cap_Hlawka330_advB3Span2Cap64p23_0_7,cap_Hlawka330_advB3Span2Cap64p23_0_8,cap_Hlawka330_advB3Span2Cap64p23_1_9,cap_Hlawka330_advB3Span2Cap64p23_1_10]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p23_1_0 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 912655381796660766810468926895698729404675757277178268422013376502819278502905955149656908346887143049318670988765227642403935025736847132552205463475768159130512473571179667851602292401012495648548857015883101652924785565019220060769344210043136 (-1102521559628965961001/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_1 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 896391235046131019476004825021518428964429146533291850347368532023352326472096921155112417900365685219069751007609437624061637463686556142189955293399853518038108368420187326743662267177877324331151548318255403331744545399767702031953459482177793 (-2256357900860472337413/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_2 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 2286788569897117012703364560114790925506891822500093144787588305996422990556858694536658209090505057518421375599017078650192164182092704156097315657175593283566493586506249438613734796540285342418782023149540509227048559891981546620941935745925376 (-556992951330561699711/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_3 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 1647894147498096452890166880761112435292938609000399319461069026948995510490735059410784118393903212728930518292279918156857501973501751769965824012757033795244794452203451001885865226887786445449543812050003901513520350644176223334382122911666307 (-221360412618065271207/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_4 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 448058871492619150094630323485593624627730788518111537739301595429874146572142356976085228792286215486830507865782246979389551592151131778817828425235017696917583349141864359398544485641997375352496192418653484937365833158396509434061423058686081 (-113141377837356620913/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_5 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 2229066694583441382980853002261066826759058935010824843349170987212512805057739952662980376954307766739149834592086238712868767966213408757431691410756910910459961703396141628396106877500602614086711130357328568985217108982586171569166332380283141 (-1127513252666490935943/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_6 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 1836778497446588185422585581662728826477974388611225579936421111510168458701792113703494635715552585761116640512537906422243231851499754157420609289461283234924535894202639036568247481250667766391086905650261261721460424489413477732565881433305349 (-140281489970244988653/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_7 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 2566532170103696268982496991358375284435180710368656513254481459704800615546268649775047969471577656225328389656716299754294382452601324851745963396587022753220393374440043023579729236158161212566181200897349610423461546286457876179430441204388101 (-8939065637007699/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_8 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 1546432519869347660955891888937803173006372038032248469799818862935646455289071015937128272419238949939102014420657851990679518124016683267235434655872424125068277931695064082154099438706054358996188583633673119428255960045506257775893059219964165 (-2246018832931140307119/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_9 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 953160912689404821183221426033817245681088734411824207112196931902657114813935926548169134029732161865457948549404192898829797335643713172697097168974595966541657311717931607027888452779217208349584580935542830871280084701783267637167066512814342 (-2237018479600543652079/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_10 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 1141121690545079897121073679880949910691229332677095338693811033567766243030847153010898837752241409508649071543497398101605656806217417245543365488564253707786973718667526415117651575420887998361831899291715635216333685748142388841980442246832391 (-223494557944364111391/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_11 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 767689700534881384340641519120212075670564597024168814738375029314721260569843813877626330631391103689335445992414569225002861634085339495419043830492283748027826199326101369145912014306146633826473306509721510499114046689734804826662403012989189 (-1123538343690590966067/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_12 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 711106414732551602570910150100683295659477273174403647444376755102994097574373427179787487212708757096861473942205689426617452036823831328062705906617607595204984701921940233614820356178914788805943081360772655606648356768006147638130447913234693 (-1124772579489749445759/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_13 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 1377989124446437477510707479706261358501732052138202972821524497655231463997049779029636819918826488704869981984282389752275609337674707240975459662152920094693320668325153670569620934330139784541870968548397674003831841584709035915534285583384836 (-70643596798555320369/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_14 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 2723121893572524769873388224609810268109854766820843216455581776073295285402428779047378175187525433407803340674536707707666940428062012243499286104772747111464150792853320486220517229031610475300388774584245932550998047393986371842160573318922496 (-4524675193011141/1000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_15 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 1566297316272838302578405255455332942406227078525254101627360263710142240872368790913531302309868445705011733082552541622889545546263059116222504066955751556815181283868125263767765059236283879007436348712919808448665716025160087006783096673501440 (-282797188355493362469/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_16 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 1786194262738545675349722870080842586365848752499001707464362944364323901353131973726633314505816940505195016576378792515048310562172041261394415507215105862903964205881722094018052996298647377746547277655734563064775114116941171359141727132680449 (-111829050216531608331/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_17 : ReplayLeaf 88 11 := (decodeReplayLeaf 15 682618754307099952597735614929533666934555409051716158685351579584684668756557756043469436504990027373567028943566698365584119511311181732600174594843777019094437419473496962703600657576541398077575985964733682480814808617023025416 (-280895669459786091519/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_18 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 332069229277438963816091311108417939943476370060849628707564966047639155330837648956953200647730671391949541874620543809973165776121512333355057216342318846871280863201354626768709660839557047685297721226612597528634664454758160160616035613081730 (-138303952670611612017/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_1_19 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 19936895028126799653237180832436571161861250934451961881639784733569733949638706511742678029799616237111756693435219651726772660884743517575672412678233387778269401123690550378799780630926274723561519232984291325386543708130086298932104462139653 (-69716221661505744351/15625000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p23_1 : ChartTree 88 11 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_4)
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_5)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_6))
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_7)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_8)))
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_9)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_10))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_11))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_12)))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_13)
        (.split 0 false
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_14)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_15))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_16)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_17)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_18)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p23_1_19))))

private theorem support_Hlawka330_advB3Span2Cap64p23_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p23_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_0.Valid model_Hlawka330_advB3Span2Cap64p23_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p23_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_1.Valid model_Hlawka330_advB3Span2Cap64p23_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p23_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_2.Valid model_Hlawka330_advB3Span2Cap64p23_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p23_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_3.Valid model_Hlawka330_advB3Span2Cap64p23_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p23_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_4.Valid model_Hlawka330_advB3Span2Cap64p23_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p23_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_5.Valid model_Hlawka330_advB3Span2Cap64p23_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p23_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_6.Valid model_Hlawka330_advB3Span2Cap64p23_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p23_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_7.Valid model_Hlawka330_advB3Span2Cap64p23_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p23_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_8_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_8.Valid model_Hlawka330_advB3Span2Cap64p23_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p23_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_9_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_9.Valid model_Hlawka330_advB3Span2Cap64p23_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p23_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_10_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_10.Valid model_Hlawka330_advB3Span2Cap64p23_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p23_1_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_11_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_11.Valid model_Hlawka330_advB3Span2Cap64p23_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p23_1_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_12_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_12.Valid model_Hlawka330_advB3Span2Cap64p23_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p23_1_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_13_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_13.Valid model_Hlawka330_advB3Span2Cap64p23_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p23_1_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_14_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_14.Valid model_Hlawka330_advB3Span2Cap64p23_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p23_1_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_15_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_15.Valid model_Hlawka330_advB3Span2Cap64p23_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p23_1_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_16_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_16.Valid model_Hlawka330_advB3Span2Cap64p23_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p23_1_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_17_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_17.Valid model_Hlawka330_advB3Span2Cap64p23_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p23_1_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_18_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_18.Valid model_Hlawka330_advB3Span2Cap64p23_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p23_1_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_1_19_valid : leaf_Hlawka330_advB3Span2Cap64p23_1_19.Valid model_Hlawka330_advB3Span2Cap64p23_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p23_1_19 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p23_1 : tree_Hlawka330_advB3Span2Cap64p23_1.Valid model_Hlawka330_advB3Span2Cap64p23_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p23_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p23_1_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p23_1_2_valid,leaf_Hlawka330_advB3Span2Cap64p23_1_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p23_1_4_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p23_1_5_valid,leaf_Hlawka330_advB3Span2Cap64p23_1_6_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p23_1_7_valid,leaf_Hlawka330_advB3Span2Cap64p23_1_8_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p23_1_9_valid,leaf_Hlawka330_advB3Span2Cap64p23_1_10_valid⟩,leaf_Hlawka330_advB3Span2Cap64p23_1_11_valid⟩,leaf_Hlawka330_advB3Span2Cap64p23_1_12_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p23_1_13_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p23_1_14_valid,leaf_Hlawka330_advB3Span2Cap64p23_1_15_valid⟩,leaf_Hlawka330_advB3Span2Cap64p23_1_16_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p23_1_17_valid,⟨leaf_Hlawka330_advB3Span2Cap64p23_1_18_valid,leaf_Hlawka330_advB3Span2Cap64p23_1_19_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p23_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p23_1.orders model_Hlawka330_advB3Span2Cap64p23_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p23_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p23_1.orders model_Hlawka330_advB3Span2Cap64p23_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p23_1.orders model_Hlawka330_advB3Span2Cap64p23_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p23_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_8_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_1_9_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_1_10_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p23_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p23_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p23_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p23_1.signs i (model_Hlawka330_advB3Span2Cap64p23_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p23_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p23_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p23_1 valid_Hlawka330_advB3Span2Cap64p23_1
private def model_Hlawka330_advB3Span2Cap64p23_2 : ChartReplay 64 30 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 215829584330105935463888126549200163467387271289325291765069089949471737628617560198923679367322613816957869393043284556026677624812099085373086481920741414792846162777081431602308934201684561502658212529063007027160186193302086513617281178962180728170819867050871947199006673942031471174804484258097368595606052602234855087377846924032790837182894701362014903011078819637328890056924837963209884802516019243538310051862749724476323385842137162766744229108036497576173739190078346692009818273748914556555323771656341610989412781475371925672036152521536996959742072207949993846204879808719323408285905103605106018009706931177409584937356841352941051723325322319458273190886752216928068624992828164527412603348914531511237849670231283804741829592098561851846391299842175080563680 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p23_0_0,cap_Hlawka330_advB3Span2Cap64p23_0_2,cap_Hlawka330_advB3Span2Cap64p23_0_3,cap_Hlawka330_advB3Span2Cap64p23_1_10,cap_Hlawka330_advB3Span2Cap64p23_0_1,cap_Hlawka330_advB3Span2Cap64p23_0_8,cap_Hlawka330_advB3Span2Cap64p23_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p23_2_0 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3115587470312066015061640046287690663750652812618455648880594495741121756930686893100601876849410696144580989091962855596131909309318321631618780871514798209269709462143684123272662642835338304087587180212023682581561357538627264410857905671078144 (-141464684299232367/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_2_1 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3142285939632002450282138316759933519515505587481166965157062778557311066677780865001082609192751998793486478991201886644527079294579251034077461263225493558342082649298707148311475000094865292826984987472904471524128656370105785238419642489442434 (-44410581565686582051/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_2_2 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3082957958435669530656797777042127400494777607616375658912913205088996510213109696385913573934494892522776175872885964570064131518675527355916864046235682336500794270775685516715251208657934694481579794258640588212636877533150252916837974892753155 (-44874933126855975687/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_2_3 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 2753189090668428880919633297440713128077301424276090692220069717733084445860147904001621411184650087684644760414636310184437038853748358136317102167373045914116580311161423775292611264301261209581449526204823941431118178563712064117948026600866051 (-225529160322295061163/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_2_4 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 2738707986605410362193857588273705722627287051096210563951301785686301138018070680061162414439307824682151617301596597397615958322866160188617823818880257881170376737894991369729639918000382626998550942201068487038053347476634971909078624649576704 (-2197781284254250743/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_2_5 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 2096597341213643377804020457756053529536494518458034278927995531031349215234217598120609307958897895891242161670116103455966655012030033270070388279884047130915152275472727157904559602816582928367706523212997547398412159420227738910709797662118018 (-1065816582403613065983/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_2_6 : ReplayLeaf 30 7 := (decodeReplayLeaf 11 1496108274813393048009711810889675927957087732202789077549729157322738137902396401984505290667113599413350657289972867878063505001851899353609165911244802013725543334147 (-111391440802388602119/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p23_2 : ChartTree 30 7 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_2_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_2_1))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_2_2)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_2_3)))
    (.split 0 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_2_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_2_5))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p23_2_6))

private theorem support_Hlawka330_advB3Span2Cap64p23_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p23_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p23_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p23_2_0.Valid model_Hlawka330_advB3Span2Cap64p23_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p23_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p23_2_1.Valid model_Hlawka330_advB3Span2Cap64p23_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p23_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p23_2_2.Valid model_Hlawka330_advB3Span2Cap64p23_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p23_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p23_2_3.Valid model_Hlawka330_advB3Span2Cap64p23_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p23_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p23_2_4.Valid model_Hlawka330_advB3Span2Cap64p23_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p23_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_2_5_valid : leaf_Hlawka330_advB3Span2Cap64p23_2_5.Valid model_Hlawka330_advB3Span2Cap64p23_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p23_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_2_6_valid : leaf_Hlawka330_advB3Span2Cap64p23_2_6.Valid model_Hlawka330_advB3Span2Cap64p23_2 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p23_2_6 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p23_2 : tree_Hlawka330_advB3Span2Cap64p23_2.Valid model_Hlawka330_advB3Span2Cap64p23_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p23_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p23_2_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p23_2_2_valid,leaf_Hlawka330_advB3Span2Cap64p23_2_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p23_2_4_valid,leaf_Hlawka330_advB3Span2Cap64p23_2_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p23_2_6_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p23_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p23_2.orders model_Hlawka330_advB3Span2Cap64p23_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p23_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p23_2.orders model_Hlawka330_advB3Span2Cap64p23_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p23_2.orders model_Hlawka330_advB3Span2Cap64p23_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p23_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_1_10_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_8_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p23_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p23_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p23_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p23_2.signs i (model_Hlawka330_advB3Span2Cap64p23_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p23_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p23_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p23_2 valid_Hlawka330_advB3Span2Cap64p23_2
private def model_Hlawka330_advB3Span2Cap64p23_3 : ChartReplay 64 30 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 215829584330105935463888126549200163467387271289325291765069089949471737628617560198923679367322613816957869393043284556026677624812099085373086481920741414792846162777081431602308934201684561502658212529063007027160186193302086513617281178962180728170819867050871947199006673942031471174804484258097368595606052602234855087377846924032790837182894701362014903011078819637328890056924837963209884802516019243538310051862749724476323385842137162766744229108036497576173739190078346692009818273748914556555323771656341610989412781475371925672036152521536996959742072207949993846204879808719323408285905103605106018009706931177409584937356841352941051723325322319458273190886752216928068624992828164527412603348914531511237849670231283804741829592098561851846391299842175080563680 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p23_0_0,cap_Hlawka330_advB3Span2Cap64p23_0_2,cap_Hlawka330_advB3Span2Cap64p23_0_3,cap_Hlawka330_advB3Span2Cap64p23_1_10,cap_Hlawka330_advB3Span2Cap64p23_0_1,cap_Hlawka330_advB3Span2Cap64p23_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p23_3_0 : ReplayLeaf 30 6 := (decodeReplayLeaf 16 3115587470312066015061640046287690663750652812618455648880594495741121756930686893100601876849410696144580989091962855596131909309318321631618780871514798209269709462143684123272662642835338304087587180216078400949048283986282339542043878723911936 (-565858736499599193/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_3_1 : ReplayLeaf 30 6 := (decodeReplayLeaf 16 3142285939632002450282138316759933519515505587481166965157062778557311066677780865001082609192751998793486478991201886644527079294579251034077461263225493558342082649298707148311475000094880859585571292218238310465003613510591903457174706583703682 (-44410581356941801011/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_3_2 : ReplayLeaf 30 6 := (decodeReplayLeaf 16 3082957958435669530656797777042127400494777607616375658912913205088996510213109696385913573934494892522776175872885964570064131518675527355916864046235682336500794270775685516715251208657934694481579794259710219476226494594106303475028510988448003 (-44874933070871277687/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_3_3 : ReplayLeaf 30 6 := (decodeReplayLeaf 16 2753189090668428880919633297440713128077301424276090692220069717733084445860147828350291149205401997842001305279503268571872998682825415451019195874241371221241297634207674005453722151359914060465905647181576307458242666592496589930475141164220675 (-140955726290620773/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_3_4 : ReplayLeaf 30 6 := (decodeReplayLeaf 16 2738707986605410362193857588273705722627287051096210563951301785686301138018070680061162414439307824682151617301596597397615958322866160188617823818880257881170376737894991369729639918000382626998550942200471372234707844406896028379314783469404416 (-2197781285767307691/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_3_5 : ReplayLeaf 30 6 := (decodeReplayLeaf 16 2096597341213643377804020457756053529536494518458034278927995531031349215234217598120609307959720192807997028042428940884479993260303527127319887650330000116417103467583076274275613397251088404453833454699072843849649736580517506944764295814467714 (-1065816596230142135691/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p23_3_6 : ReplayLeaf 30 6 := (decodeReplayLeaf 11 1496108274813393048009711810889675927957087732196075950124096772608785087779125875424133611041916944514081539030466578238517486036881968774286700009427758980703378702595 (-556957207249759211457/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p23_3 : ChartTree 30 6 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_3_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_3_1))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_3_2)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_3_3)))
    (.split 0 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_3_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p23_3_5))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p23_3_6))

private theorem support_Hlawka330_advB3Span2Cap64p23_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p23_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p23_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p23_3_0.Valid model_Hlawka330_advB3Span2Cap64p23_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p23_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_3_1_valid : leaf_Hlawka330_advB3Span2Cap64p23_3_1.Valid model_Hlawka330_advB3Span2Cap64p23_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p23_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_3_2_valid : leaf_Hlawka330_advB3Span2Cap64p23_3_2.Valid model_Hlawka330_advB3Span2Cap64p23_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p23_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_3_3_valid : leaf_Hlawka330_advB3Span2Cap64p23_3_3.Valid model_Hlawka330_advB3Span2Cap64p23_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p23_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_3_4_valid : leaf_Hlawka330_advB3Span2Cap64p23_3_4.Valid model_Hlawka330_advB3Span2Cap64p23_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p23_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_3_5_valid : leaf_Hlawka330_advB3Span2Cap64p23_3_5.Valid model_Hlawka330_advB3Span2Cap64p23_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p23_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p23_3_6_valid : leaf_Hlawka330_advB3Span2Cap64p23_3_6.Valid model_Hlawka330_advB3Span2Cap64p23_3 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p23_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p23_3_6 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p23_3 : tree_Hlawka330_advB3Span2Cap64p23_3.Valid model_Hlawka330_advB3Span2Cap64p23_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p23_3_0_valid,leaf_Hlawka330_advB3Span2Cap64p23_3_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p23_3_2_valid,leaf_Hlawka330_advB3Span2Cap64p23_3_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p23_3_4_valid,leaf_Hlawka330_advB3Span2Cap64p23_3_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p23_3_6_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p23_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p23_3.orders model_Hlawka330_advB3Span2Cap64p23_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p23_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p23_3.orders model_Hlawka330_advB3Span2Cap64p23_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p23_3.orders model_Hlawka330_advB3Span2Cap64p23_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p23_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_1_10_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p23_0_8_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p23_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p23_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p23_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p23_3.signs i (model_Hlawka330_advB3Span2Cap64p23_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p23_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p23_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p23_3 valid_Hlawka330_advB3Span2Cap64p23_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p23_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p23_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p23_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p23_3 p ha hb X h

#print axioms solution
