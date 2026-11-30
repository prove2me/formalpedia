-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p24
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:09:23.365217+00:00
-- url     : https://prove2.me/submissions/2bb57bf2-e979-4105-ad56-bf229ea24b45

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
private def cap_Hlawka330_advB3Span2Cap64p24_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p24_0_0_valid : cap_Hlawka330_advB3Span2Cap64p24_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p24_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p24_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p24_0_1_valid : cap_Hlawka330_advB3Span2Cap64p24_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p24_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p24_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p24_0_2_valid : cap_Hlawka330_advB3Span2Cap64p24_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p24_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p24_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p24_0_3_valid : cap_Hlawka330_advB3Span2Cap64p24_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p24_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p24_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p24_0_4_valid : cap_Hlawka330_advB3Span2Cap64p24_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p24_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p24_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p24_0_5_valid : cap_Hlawka330_advB3Span2Cap64p24_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p24_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p24_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p24_0_6_valid : cap_Hlawka330_advB3Span2Cap64p24_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p24_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p24_0 : ChartReplay 64 80 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 6783295964560940565955407901086728443096173361054801997741875346385050666401825837412883331378292734235636091034898650327182828308838610336701731262218171634293954404017194416345966651495128086287534308304725430123595400437137088141641467549448226490998349168610556119586020494856160648448743746917171639671956493185514316347127157922935999702524014743029019011374907481326605845604611578195979121595666586590218180366802608257270119469020404770750438846180531753817293027844971614731413373464363937683957500849210502806933367724849267602779748712901038866534905698402514333469728773823115923939659295851960883597470630182204711576630773762872432132580858059623232871411202184912683457581103168498694671685538804076231692858874504814992284606404218003339945762988268029719351602108315431236421189134593529123605514088371426674079924344469143094265094469185405923062733282483438536845388165047320588518258216804214729988125806836984621520921739017472424804763177963836555888569586295053620721253162395855989615759452097282623138912965384676096339047217971112564711093069176588240296775762558224825748130872986744196134594512663888274761568153032717402411912059082520419286160447719054500570123153252232266641609584626929395395926443483541016942171834084998213900007787936316343713010098586925325237233691526330430719578893785831243064758436926353189700845993754192473273888072448186626732336326517329346261392111530510782508863057761143709143463714549769557501260535418013184925907687319500760532818438723642170756852685690235795021827954460080594791652873702366123979080942697055289974036246700243080303712722950513655001880038443584245061588541881365058302012754518651219638618836036167629483870084019459073353150873895829472038273072949028424117725697907981621384377003881619173373783333768749715960728860853896870526514560412714624697951869686071927713935599415029747262191802634567373102192392200135187630162883412182860951433281254513866971168553327525282962555031350840198624636908824212796305104286663430876249995490187612911053280594372949520359826891076326837742 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p24_0_0,cap_Hlawka330_advB3Span2Cap64p24_0_1,cap_Hlawka330_advB3Span2Cap64p24_0_2,cap_Hlawka330_advB3Span2Cap64p24_0_3,cap_Hlawka330_advB3Span2Cap64p24_0_4,cap_Hlawka330_advB3Span2Cap64p24_0_5,cap_Hlawka330_advB3Span2Cap64p24_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p24_0_0 : ReplayLeaf 80 7 := (decodeReplayLeaf 11 931967654297908180923080632454960071374048445297916810627644074881325875020882551508362323426009609695314431861614226880892054735931342512586743460729413009203128140032 (-110348725643085472773/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_1 : ReplayLeaf 80 7 := (decodeReplayLeaf 16 1614630653311950026088718483665868366497466529134946779954609552238021906227730394159456043384737519123590283824670761905626524767542827939821252755867577938124783633177826885750091744627249538147789317377360504462322660235960003921899819746951424 (-1130881243236588638733/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_2 : ReplayLeaf 80 7 := (decodeReplayLeaf 16 408150935346490242263057066629281977281251896419275697927045157477167382332740945263126756818622201590999222611702567349719716940737757322509270960082032916255030553577670887522123000238447800271769194372102433778041444898705886270222157411746049 (-1123018484905229391/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_3 : ReplayLeaf 80 7 := (decodeReplayLeaf 16 1186771412244271509053898921610667781158756896638141514761625678738480097839472004283884460697198409907552819687670648148711898767799768936269347844242649226658570368746840462036410289758928755864711306192604519593180894189000384547424938083463299 (-1081522586260882881/244140625000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_4 : ReplayLeaf 80 7 := (decodeReplayLeaf 16 63165814925006416348248934287707917038008396329247760253735028128341677474447874294999085327694878675243333990723215987818041904326732863344089244733253805022598613910747559575392175027281410418056643859121751826517421031014764371515453800980609 (-56384322964144319919/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_5 : ReplayLeaf 80 7 := (decodeReplayLeaf 16 2737423846841522146392922979951643000400515607269671031989894013117500678232596093311939329205210496222383965119989326558474367233719879515787588789443995282474556215162012469950036424700673068417798527967621933201514747383435158068921931614093573 (-2251444739983216503/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_6 : ReplayLeaf 80 7 := (decodeReplayLeaf 16 620242892777717245300027586585984393803709213876071962023772507191012796016742288854867478773309647026843017212343572293476853533371629348238594061133595754529126869371962355224266373416597260128560071907507982965991805863286347451298841666957573 (-112787011058116974567/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_7 : ReplayLeaf 80 7 := (decodeReplayLeaf 16 306606869179927964060316573033439022801426858834615966882378688985878151052325788331431442311261723978215956616613789429097646216537921298125521903784888101291490880064513746286635581324328001941298046331644225685897545769343633648135713915650309 (-452012171487557500359/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_8 : ReplayLeaf 80 7 := (decodeReplayLeaf 16 1434025685159134524559851939445081163973465053908367788512893476852188747192636946656524812131649126843809332721306679238146420586952500384060566940392604179177925633230948660567719126281466535100696944769709158138334167455383773058928758904660229 (-55692250433314549719/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_9 : ReplayLeaf 80 7 := (decodeReplayLeaf 15 196062035852009993915952780304312417654580071384941818750822061156084478098184458685287477215999392427993046238869189861986920137820136299935137563144113466595227249354331165025403791741619993081528176626038470209109830199215923461 (-225482436583886089167/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_10 : ReplayLeaf 80 7 := (decodeReplayLeaf 16 196738672589582109546905631666700865214505764552626068359282813117043511630579144103366434243772585954307341371063282086483842323962803420682807813223181264058520046748748812393860363488677961619137965327960734082204312422324870114144444606198019 (-224120912768852597457/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_11 : ReplayLeaf 80 7 := (decodeReplayLeaf 16 572110898518160642213991635807518643356026052376383516569662028315218194007334166875439436855191942052045277312604492264848424890034556929984422061000375123578485073467963213870271203071104329327077627993839363265368561706941137493638850628518150 (-55401567992044838151/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_12 : ReplayLeaf 80 7 := (decodeReplayLeaf 16 3086518860471346779869612798560645927404852691483721428285116777394646621636003011382453934186355908969025959122965962113876847160646369628466301111851618379975332499027655274904743258686126169206330081273459790985314784262617123619560349166960896 (-2223574688133636063/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_13 : ReplayLeaf 80 7 := (decodeReplayLeaf 16 2008066400104542750882751139411820712535739793604894230751942145985842568975853848885703009697766447034723748189744563438702364153222934833590832086322260555895142034368297056588436125546961244472987065836867084296452250562295726237521782815027456 (-2253927874337010294411/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_14 : ReplayLeaf 80 7 := (decodeReplayLeaf 16 1635910657638024942186554351799753078499902052786046747391283078003180364954154846189416391255296455679549072575029721230078657287758697405723031330143303713661779525983265138816024467770503644210391981353372437974661319307998119350060393273593984 (-1126533660069907113753/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_15 : ReplayLeaf 80 7 := (decodeReplayLeaf 16 752116552826890704098440468397715924506831806603408249241012411895789256428769572086695872657982292162028285807108320503193057806915131806950719008845516914233485872398815330303530241502718476102096678923948075257661210640286306404351655578882178 (-135773721303732609921/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_16 : ReplayLeaf 80 7 := (decodeReplayLeaf 16 1779968368918883926518707973817863917313487543835319398605020225123126955049901020736343094458181636696809040693873877120993227884519363751930887955708740725364957097549518681093680626361427455311183336820421614585409836804128088755681299736567936 (-1103012382974531684157/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_0_17 : ReplayLeaf 80 7 := (decodeReplayLeaf 11 770897233562184923880225851542518515723121796342940401832326488139530681194111613714235853914329295653220271089756632014032579299415959943129847886214702345800853192965 (-27423266264204720871/6250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p24_0 : ChartTree 80 7 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_1))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_4)
        (.split 2 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_5)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_6))
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_7)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_8)))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_9))))
    (.split 1 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_10)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_11))
      (.split 0 false
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_12)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_13))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_14))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_15))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_16)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_0_17))))

private theorem support_Hlawka330_advB3Span2Cap64p24_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p24_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_0.Valid model_Hlawka330_advB3Span2Cap64p24_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p24_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_1.Valid model_Hlawka330_advB3Span2Cap64p24_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p24_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_2.Valid model_Hlawka330_advB3Span2Cap64p24_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p24_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_3.Valid model_Hlawka330_advB3Span2Cap64p24_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p24_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_4.Valid model_Hlawka330_advB3Span2Cap64p24_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p24_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_5.Valid model_Hlawka330_advB3Span2Cap64p24_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p24_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_6.Valid model_Hlawka330_advB3Span2Cap64p24_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p24_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_7.Valid model_Hlawka330_advB3Span2Cap64p24_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p24_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_8.Valid model_Hlawka330_advB3Span2Cap64p24_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p24_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_9.Valid model_Hlawka330_advB3Span2Cap64p24_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p24_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_10.Valid model_Hlawka330_advB3Span2Cap64p24_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p24_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_11.Valid model_Hlawka330_advB3Span2Cap64p24_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p24_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_12.Valid model_Hlawka330_advB3Span2Cap64p24_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p24_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_13.Valid model_Hlawka330_advB3Span2Cap64p24_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p24_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_14_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_14.Valid model_Hlawka330_advB3Span2Cap64p24_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p24_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_15_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_15.Valid model_Hlawka330_advB3Span2Cap64p24_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p24_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_16_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_16.Valid model_Hlawka330_advB3Span2Cap64p24_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p24_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_0_17_valid : leaf_Hlawka330_advB3Span2Cap64p24_0_17.Valid model_Hlawka330_advB3Span2Cap64p24_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p24_0_17 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p24_0 : tree_Hlawka330_advB3Span2Cap64p24_0.Valid model_Hlawka330_advB3Span2Cap64p24_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p24_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p24_0_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p24_0_2_valid,leaf_Hlawka330_advB3Span2Cap64p24_0_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p24_0_4_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p24_0_5_valid,leaf_Hlawka330_advB3Span2Cap64p24_0_6_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p24_0_7_valid,leaf_Hlawka330_advB3Span2Cap64p24_0_8_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p24_0_9_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p24_0_10_valid,leaf_Hlawka330_advB3Span2Cap64p24_0_11_valid⟩,⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p24_0_12_valid,leaf_Hlawka330_advB3Span2Cap64p24_0_13_valid⟩,leaf_Hlawka330_advB3Span2Cap64p24_0_14_valid⟩,leaf_Hlawka330_advB3Span2Cap64p24_0_15_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p24_0_16_valid,leaf_Hlawka330_advB3Span2Cap64p24_0_17_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p24_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p24_0.orders model_Hlawka330_advB3Span2Cap64p24_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p24_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p24_0.orders model_Hlawka330_advB3Span2Cap64p24_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p24_0.orders model_Hlawka330_advB3Span2Cap64p24_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p24_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p24_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p24_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p24_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p24_0.signs i (model_Hlawka330_advB3Span2Cap64p24_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p24_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p24_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p24_0 valid_Hlawka330_advB3Span2Cap64p24_0
private def cap_Hlawka330_advB3Span2Cap64p24_1_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p24_1_6_valid : cap_Hlawka330_advB3Span2Cap64p24_1_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p24_1_6) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p24_1 : ChartReplay 64 78 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1033855734082356567641488116851928775899952514947804137004069938549557520018684074678870442526062620795172310290082474148785591694359101635405911867845429344544553719830322169020719126200946247506407097780393111486338793045320535847862880246016617362088105163341137559583574212961831388934301815341949666909318905134372427476842947944727973656293940684804619975407256201710764163890835961891360875219385869178718901287596668136926888749554031223065682175309051007515295948687460415143154041595093761520068160356697777264025585308373896557714398728789106833245364390066406130039360886424571150223770444168655487608893095823396308412427768240180006797243188817540620637597152161651373636923673759123071726521753565007305454748380997290308657290172906576402301029780047152406134457444878682880435665395138979568010023913875656749532793017595341318522731425754576493998060178646682290225953896843152360555267424396035289855905812130575873949768914746047467120739301429492225528847911857934557947737062568475691645480912925913809932567664528242584132995594924860802578144459059687006350968385889884728261225567146859608399618913734537841392960383517207728023938907473859200918396665016961253648168253748876134748308241293901853854473824509347984206848348286469326805340288642822455066139126510102856633508350155990654088162587003068666620884218766811941313593212599761415033772938780947773451862340550778357427922893697026833358926068620086081938021614461031902847764143612083244802065221036099054563710394613374702165041069670192382276031471041321976741684401998673938774403499680901822849744094369269087345913144644525985196281026148226465120176148894037328882315105788621554533987104784213761148317729297517390155968961944056389759419472487238090692540126201706083414439415139602451500565228338435183723093860502933545122897311496771050350769346534965625903274490225270205518028281787831088278760934136207670773069341630114034906409661622115342034691220399503557425132268033538492332805122720104444717731560838605234352991 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p24_0_0,cap_Hlawka330_advB3Span2Cap64p24_0_1,cap_Hlawka330_advB3Span2Cap64p24_0_2,cap_Hlawka330_advB3Span2Cap64p24_0_3,cap_Hlawka330_advB3Span2Cap64p24_0_5,cap_Hlawka330_advB3Span2Cap64p24_0_6,cap_Hlawka330_advB3Span2Cap64p24_1_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p24_1_0 : ReplayLeaf 78 7 := (decodeReplayLeaf 13 2950827199075717981059704284350760777162038509479463284075242929325247350421377604415354570903756569509746810514160272041556240602588442352559915388820890672356113725693007201044635758693904687268096 (-551022363390573376389/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_1 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 3420367354912666762206719992449213887424012524895229263383060850624723300613326153396947618131016118031845289564928988545674628823980072720983505814001952766750580342421449896277964337610671557910060630997431119510194069758767000729887961588400384 (-6955004684963367/1562500000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_2 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 467120614954780544334698961714267979336669437513015066130768318899568025110159551455525925511071273259268163497703601309039206202208228557456268912603963486890018276245913422220974090547992327234451673433141618567439900455830815225282792051810561 (-1119197097851987186787/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_3 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 2440760524668549569139236552117474887122694871977235543937817852269544290257298647540890747431963082982735207725501198096011695571459319522208832299505668608015091695624834026252355146115112775313042244728844054736925510134766158010566141499281539 (-440998900904233018359/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_4 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 25580535743755047356773197019370032947868790540330646596254945190356258420590521446882752656323384532685799333596740971946005024327641405215943070809064337684284873241977765422586211378263039939290419031243322655232675349337863721598352589664385 (-1131646928217719150877/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_5 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 2644420908084057409729115900154345163316427639562230992132252464949131653550721044075614694000787793148070268954405881796894535697045632643675118896540890873807575831828672454610178039631366667015479669940141376369014339792742352509889583021691140 (-1127152926375240150777/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_6 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 615460337566528887874407687549906216325068379114011500689612148782724886686316958623317242238968927398755670857436873881395749903622371099630876970843729009732123534515007862893313428810236614670752536973537665033429294868598121424174798053249284 (-2258046992006540377629/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_7 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 397169679311997659412208094693862688905964941953035869035511832988420644094988665134272250388002956369090260991673659008883586061646709534999161600392862771090627901043973658531535334642326613559105421831733820680964370898000983240135956227178756 (-1129268896951157257131/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_8 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 306380938097151177360070030704167667616743422922882001118661056246225832222061280356778967434503936440923214722806062520418591349034921805836490688825717947050031763497728628394616677759119057415692969887053163156948911678878786196941086594818308 (-11311613110493470311/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_9 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 2574979815076076420170608744532955989630394678970962381246223189061574947358937901352478846063672600501949553110673964895498160453161363285792867971111989000744946433842592918674534078225873768995497354463929907855426150078638546871912064564924676 (-139077109741964430387/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_10 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 699454033464162340913553462823828909866720017262429592757385688199344737774818883584099388314780806844604813664719024027152751383259696515591585589388765366326424446695395354245296425888005892525759243961510137986969708105579090323592946994594052 (-281728528440914029167/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_11 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 1025621418076638104895154975592038080980903431404746982617160847057623116076053161247974077774520370390259090574437642915847349451322195117768708919191412995084921600757437551589704670558004167319330481993880487321714556891908801261368053100990723 (-1130905940036720513529/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_12 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 2921171168889695547327846136311679770509039487139033605748483244422245747923582902107146639523843565857025159943002910850300372615213892099594477846182887271211892191494352502671930910737213883425333715631041089866098505849024573334144899410264320 (-2244243924970281036039/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_13 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 1024146901291304560427278024189311564891631059570070484039355349250848392307263346089559392448756393274667943000638011045750696041898527749835810880956091872407494232717452229038787277372192987344174994557238914118849015513576711678855824777625856 (-225654768104909291163/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_14 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 935409850814206215119210238470911780990631612830659105365032793473167360119715395712620855394264292240007461828191515058560459156829780624779727740851145331786420736972822083025144089438808845026924701879458916352537804808623123614923685504336128 (-45133914144152495157/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_15 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 1537477767189960703207186465441140498550458475204123075111199718744179501365808789568324108896811600596168115212623859760085330480458646996503386606987273373268281320184458934845212944146548528659099853224408530240241238462001703470467670785097985 (-8734792746628379379/1953125000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_16 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 158125294979892793351598173636306752952189165368512546655118123433712796212453717879645587301567688634491848809984756546495398472607095294048512092516383252822694594600138328926750832435055103763314122142570193041266968887129423133301234554622082 (-1120285422853119491097/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_17 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 30437611225618173593418153471560368767857026242101298334356995421054290236854245938485424354811249721408452862368440002689055194441962213611774327217289559851663404514512394614603960348256206011629898959794226067703250008122277821240414587244804 (-548347834639150457403/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_1_18 : ReplayLeaf 78 7 := (decodeReplayLeaf 11 63433774426536357544069663688434463304971634145038669690854834098686961092970044764791711186568828071144920497253917459862270014860239388184146120059762659628254462212 (-220223499621455143473/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p24_1 : ChartTree 78 7 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_1))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_4)
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_5)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_6))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_7))
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_8)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_9))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_10)))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_11)
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_12)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_13))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_14))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_15)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_16)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_17)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_1_18))))

private theorem support_Hlawka330_advB3Span2Cap64p24_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p24_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_0.Valid model_Hlawka330_advB3Span2Cap64p24_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p24_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_1.Valid model_Hlawka330_advB3Span2Cap64p24_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p24_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_2.Valid model_Hlawka330_advB3Span2Cap64p24_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p24_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_3.Valid model_Hlawka330_advB3Span2Cap64p24_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p24_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_4.Valid model_Hlawka330_advB3Span2Cap64p24_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p24_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_5.Valid model_Hlawka330_advB3Span2Cap64p24_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p24_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_6.Valid model_Hlawka330_advB3Span2Cap64p24_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p24_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_7.Valid model_Hlawka330_advB3Span2Cap64p24_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p24_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_8_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_8.Valid model_Hlawka330_advB3Span2Cap64p24_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p24_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_9_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_9.Valid model_Hlawka330_advB3Span2Cap64p24_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p24_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_10_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_10.Valid model_Hlawka330_advB3Span2Cap64p24_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p24_1_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_11_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_11.Valid model_Hlawka330_advB3Span2Cap64p24_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p24_1_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_12_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_12.Valid model_Hlawka330_advB3Span2Cap64p24_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p24_1_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_13_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_13.Valid model_Hlawka330_advB3Span2Cap64p24_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p24_1_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_14_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_14.Valid model_Hlawka330_advB3Span2Cap64p24_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p24_1_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_15_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_15.Valid model_Hlawka330_advB3Span2Cap64p24_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p24_1_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_16_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_16.Valid model_Hlawka330_advB3Span2Cap64p24_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p24_1_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_17_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_17.Valid model_Hlawka330_advB3Span2Cap64p24_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p24_1_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_1_18_valid : leaf_Hlawka330_advB3Span2Cap64p24_1_18.Valid model_Hlawka330_advB3Span2Cap64p24_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p24_1_18 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p24_1 : tree_Hlawka330_advB3Span2Cap64p24_1.Valid model_Hlawka330_advB3Span2Cap64p24_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p24_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p24_1_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p24_1_2_valid,leaf_Hlawka330_advB3Span2Cap64p24_1_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p24_1_4_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p24_1_5_valid,leaf_Hlawka330_advB3Span2Cap64p24_1_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p24_1_7_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p24_1_8_valid,leaf_Hlawka330_advB3Span2Cap64p24_1_9_valid⟩,leaf_Hlawka330_advB3Span2Cap64p24_1_10_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p24_1_11_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p24_1_12_valid,leaf_Hlawka330_advB3Span2Cap64p24_1_13_valid⟩,leaf_Hlawka330_advB3Span2Cap64p24_1_14_valid⟩,leaf_Hlawka330_advB3Span2Cap64p24_1_15_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p24_1_16_valid,⟨leaf_Hlawka330_advB3Span2Cap64p24_1_17_valid,leaf_Hlawka330_advB3Span2Cap64p24_1_18_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p24_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p24_1.orders model_Hlawka330_advB3Span2Cap64p24_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p24_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p24_1.orders model_Hlawka330_advB3Span2Cap64p24_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p24_1.orders model_Hlawka330_advB3Span2Cap64p24_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p24_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_1_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p24_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p24_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p24_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p24_1.signs i (model_Hlawka330_advB3Span2Cap64p24_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p24_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p24_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p24_1 valid_Hlawka330_advB3Span2Cap64p24_1
private def model_Hlawka330_advB3Span2Cap64p24_2 : ChartReplay 64 88 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 8708611289394604189961954960599197342443013083985524208208871871140298070366106468334026883097034951829717774544250517938418257070385509996123045634326191640799626557796368491622413985815580024216918681166449431314331368531708981963408028310047171662581029816374455234820432521923039307595856088344048609300229099058153575121145756481959041636668196833802819547508688514375266351881068547034580143612237426248748292820032428195981396681897497344216679295480005337216673410389685978999964629667265625299545496004922757999777026054336162579565638964152654803388130443488527399099186257077054693655737001776114236773850561006685836967089089534522937802650715708699954827719225972700370974975956997664091452533059496908741944700081104136428604690375168852855904568152134059137278607684468809042410832704155784860547907129116391206280196899142288011650067999039445495118578354065140221064969836750773066501130553478123622853383438574260746741830502278221887651798562334500359836905288867248566891991882303071552491045808396848007820277120723268088385316161865704483903118744849989245173058561848503592511812136334570090623232699224871712215779470410626618305596674836317723642340045927326618989756996901478035541456927104117266555338280036618927516091793356757024422217924333999006340325969733032616784769897779641166051266009740244298755932752802357108610794755211417027385402553539830936448336311861861123770651290807248335790419015720437506424850307401403410000284287165241096702049878927308339055873410208228751361880865299318078586453332185475017789951052287810496259350029282723878041455099967871284923412324564631499341152915067764048613275234382923972221071369673833729962166135909879336766597856880489042826767723801011512280840573377296764653125537069489995558933399953409114164015928682609244268046042899592189745899276374056565019592049564836702125240042073915305548005278379093706302413355240260546719139147261357443402641452962149259531144752435296043233819887219173815291497260366764104990200490413864247210733893534518176147592971701391063525104390425554818495567369724478261649730311559238743363376245471461890133389423392024569285372464240570576688073835585003557907536303612174533571257789102796892203616425106719461730730622340252499342840514864076200544322153895 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p24_0_0,cap_Hlawka330_advB3Span2Cap64p24_0_1,cap_Hlawka330_advB3Span2Cap64p24_0_3,cap_Hlawka330_advB3Span2Cap64p24_0_6,cap_Hlawka330_advB3Span2Cap64p24_0_2,cap_Hlawka330_advB3Span2Cap64p24_0_4,cap_Hlawka330_advB3Span2Cap64p24_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p24_2_0 : ReplayLeaf 88 7 := (decodeReplayLeaf 11 1290217326666580607134600489005226984665896362783904604838821546195780914385305054025860490765184604561903921775033124755480935517623301456786144615151223048059281703168 (-137288182639165205781/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_2_1 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 468038378581899731473672674204054456376951580486334047167755384298646685112514337777775702431148983030159535408710096388834872157199556913282767832172193775441573651403535116348897393209926639114202965959729309957654636458808646431668328600748162 (-1120346861165195232651/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_2_2 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 1528777388842415218417821349628481326018735558490930025205115140079190041757038203013777902448174308825172255982285184937007219629971098787795851759809933826765364587404767592869977683528589300794998980695784809409974467690962173102613160784789760 (-17677616351760117009/3906250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_2_3 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 938873076857214712891081125511838401249250667364685582182302264344360544300625155279669577682363389408988233574900843072980118504085202395943679436040397118581783959014213789558830970085976579385128519967288733063524226903255538903854707872694529 (-2263147649590859558007/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_2_4 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 920824532978742365563398456844202116824946696457608141827137948324835044365751140805890158990306545353451854519976308472039949813292749297528891044181067588141705912258366843968808319858347988142269918447433132262319126243612349531155477874299137 (-2247203885167180889673/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_2_5 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 509463105682989267688608265211979876424813701594707341510215565893416735911525641645349509244506253748632125895923484316972272590924723172202027861958872743286437219910117969133701903078760459685594858259889662147279944697516553916778366446235906 (-44913160951941732351/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_2_6 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 3085136680057749996405455235418306970223239647808010291788638331463410597801770977730869572235552809351392699184519742134131795620629669964841167500176991238327687436347751527159022559173044520072925973203581075245519441750669152801871572631519488 (-276503131951337047917/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_2_7 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 1598191080478586696929182041085912426835838197622460810226576680733885243237889859413512787641649187853493816644568990620672627289548514080862231953842235845873790382013218289955333756659673945661864176109696289694116500751871916857928078880375041 (-557795760334117183479/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_2_8 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 11779517059027580230511707774091923057675728452199198847469806672701839538186665205622718010740831714880713212007994934700940052753014216961451314424015036600980180511693855575628278063299281611821776267120178194166526867416518286880670072352897 (-226248551982117651933/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_2_9 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 2789346372883788382573294729883733660633830525992870011424006917029044928863862583072379994339465076885322933905555534090234693925547641874811311589953489073218394248193517835748742046926742927556820816979271061134579741810006429680050412314394886 (-552990599546277443109/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_2_10 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 351281055158202768168760764852457289501412367256920586797105786405620943822778749759296832831012222124092666914439620775946215993738623270301376018716434861703555843700420675660164198610014969021026247575426217378155107495075449584362136096092422 (-2261517941890506899283/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_2_11 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 1538743569914158139592319402323699617826504632543742104837038406229651116801401976916834455348538462966922529118135569633074094777072136155508871085063090353797100230549296776672250427234758495838582430228939437867150034139296100921567129564225798 (-281210305266933641799/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_2_12 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 1180447373587175136159109106915524130484425592888083334563233133749797781536956078729631881416323527370192027577339852964765937300565882390798476352036958575321890449935528240896588251402373303229355420342609133605599957098373401046286744016617734 (-2219063452930721523/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_2_13 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 577934341201095558989441380242335731792615769873746273834860695513548618491203463776641582072795354225970773553338007725454918010088303389665153319921125586573146685458026696771010692440956858390687017837006637875088558479180570937089532879585410 (-278062846010538393753/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_2_14 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 921797411912658367646643752954163249490637279715812136596774507615831867832558850511063330788801860974892309320648481288187959411371473120680302310735635278418249975711942773807518668445164799284459460578366238213005906048750624858802130875547910 (-3408801499486849737/781250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p24_2_15 : ReplayLeaf 88 7 := (decodeReplayLeaf 11 213533355154359940905253087711883132306407198827396428564968384915535620317375132584920865837704132993293874480547049975822783684069515934450328359268776252252605088006 (-27986176667638577229/6250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p24_2 : ChartTree 88 7 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_2_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_2_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_2_2)
          (.split 2 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p24_2_3)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p24_2_4))))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p24_2_5)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_2_6)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_2_7))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p24_2_8)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_2_9)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p24_2_10)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p24_2_11))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p24_2_12))))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p24_2_13)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_2_14)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p24_2_15))))

private theorem support_Hlawka330_advB3Span2Cap64p24_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p24_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p24_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p24_2_0.Valid model_Hlawka330_advB3Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p24_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p24_2_1.Valid model_Hlawka330_advB3Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p24_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p24_2_2.Valid model_Hlawka330_advB3Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p24_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p24_2_3.Valid model_Hlawka330_advB3Span2Cap64p24_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p24_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p24_2_4.Valid model_Hlawka330_advB3Span2Cap64p24_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p24_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_2_5_valid : leaf_Hlawka330_advB3Span2Cap64p24_2_5.Valid model_Hlawka330_advB3Span2Cap64p24_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p24_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_2_6_valid : leaf_Hlawka330_advB3Span2Cap64p24_2_6.Valid model_Hlawka330_advB3Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p24_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_2_7_valid : leaf_Hlawka330_advB3Span2Cap64p24_2_7.Valid model_Hlawka330_advB3Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p24_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_2_8_valid : leaf_Hlawka330_advB3Span2Cap64p24_2_8.Valid model_Hlawka330_advB3Span2Cap64p24_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p24_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_2_9_valid : leaf_Hlawka330_advB3Span2Cap64p24_2_9.Valid model_Hlawka330_advB3Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p24_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_2_10_valid : leaf_Hlawka330_advB3Span2Cap64p24_2_10.Valid model_Hlawka330_advB3Span2Cap64p24_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p24_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_2_11_valid : leaf_Hlawka330_advB3Span2Cap64p24_2_11.Valid model_Hlawka330_advB3Span2Cap64p24_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p24_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_2_12_valid : leaf_Hlawka330_advB3Span2Cap64p24_2_12.Valid model_Hlawka330_advB3Span2Cap64p24_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p24_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_2_13_valid : leaf_Hlawka330_advB3Span2Cap64p24_2_13.Valid model_Hlawka330_advB3Span2Cap64p24_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p24_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_2_14_valid : leaf_Hlawka330_advB3Span2Cap64p24_2_14.Valid model_Hlawka330_advB3Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p24_2_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p24_2_15_valid : leaf_Hlawka330_advB3Span2Cap64p24_2_15.Valid model_Hlawka330_advB3Span2Cap64p24_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p24_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p24_2_15 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p24_2 : tree_Hlawka330_advB3Span2Cap64p24_2.Valid model_Hlawka330_advB3Span2Cap64p24_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p24_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p24_2_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p24_2_2_valid,⟨leaf_Hlawka330_advB3Span2Cap64p24_2_3_valid,leaf_Hlawka330_advB3Span2Cap64p24_2_4_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p24_2_5_valid,⟨leaf_Hlawka330_advB3Span2Cap64p24_2_6_valid,leaf_Hlawka330_advB3Span2Cap64p24_2_7_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p24_2_8_valid,⟨leaf_Hlawka330_advB3Span2Cap64p24_2_9_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p24_2_10_valid,leaf_Hlawka330_advB3Span2Cap64p24_2_11_valid⟩,leaf_Hlawka330_advB3Span2Cap64p24_2_12_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p24_2_13_valid,⟨leaf_Hlawka330_advB3Span2Cap64p24_2_14_valid,leaf_Hlawka330_advB3Span2Cap64p24_2_15_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p24_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p24_2.orders model_Hlawka330_advB3Span2Cap64p24_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p24_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p24_2.orders model_Hlawka330_advB3Span2Cap64p24_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p24_2.orders model_Hlawka330_advB3Span2Cap64p24_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p24_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p24_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p24_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p24_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p24_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p24_2.signs i (model_Hlawka330_advB3Span2Cap64p24_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p24_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p24_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p24_2 valid_Hlawka330_advB3Span2Cap64p24_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![false,true,true]],![![true,true,true],![true,true,true],![true,true,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p24_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p24_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p24_2 p ha hb X h

#print axioms solution
