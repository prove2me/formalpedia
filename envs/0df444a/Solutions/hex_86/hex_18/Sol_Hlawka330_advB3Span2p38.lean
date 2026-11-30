-- Prove2me | solution 1 for Hlawka330.advB3Span2p38
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:10:30.322349+00:00
-- url     : https://prove2.me/submissions/81429a9a-351e-48c8-a1e7-be5c2a47bcd8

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
private def cap_adv330B3Span2p38_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p38_0_0_valid : cap_adv330B3Span2p38_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p38_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p38_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p38_0_1_valid : cap_adv330B3Span2p38_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p38_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p38_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p38_0_2_valid : cap_adv330B3Span2p38_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p38_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p38_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p38_0_3_valid : cap_adv330B3Span2p38_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p38_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p38_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p38_0_4_valid : cap_adv330B3Span2p38_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p38_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p38_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p38_0_5_valid : cap_adv330B3Span2p38_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p38_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p38_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p38_0_6_valid : cap_adv330B3Span2p38_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p38_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p38_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p38_0_7_valid : cap_adv330B3Span2p38_0_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p38_0_7) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p38_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p38_0_8_valid : cap_adv330B3Span2p38_0_8.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p38_0_8) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B3Span2p38_0 : ChartReplay 64 81 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 406560684514542643489120473954884651718544896352042551895700808583591860091715401025408651544620694182377289587892336177577543207282544604653675095314531493843362994378525490760415534846117691403038351332499981777267757594583205929992747625049833964603980501327970101763880057740480521432265887423985110754687950772594320831168575881813696033965433230826345138106079547581487385297096561182021349934916755953499698318124472466586709341823307518211965208121787557717423277029111767995184862135637713264458048905435016473515959885726789798021072334183984140794185910669358324075805148599676285531569254182738038445066278175504427020727495505441698736038393362135537069868450865524714676674384566407979189977933704493497760772048093246510161710820485136331208238131427228057377653292144765675214896634492997455623694745097146371350044230696417063522079325734112146290440359910028599608343184857209451841322560775439322115042108789069104079498002188151884820038295724639388317715628489643682845555839406540845161914841434201483672016782074165526366916258371148558878788617923156064619505771187011012043118261862435912157228923182662127153567454247815128679540727027303005334959080528194943610272930734471491872416612736491980438204358783339758966101734481875503491683801773703680859721610913590375287886236143025874330976466651108486481323632868419044667673362816265580082109096694133769288991792861443025009928686253752761074665170594169735623199598138118097764297415408119214842207035484575369074818691196759505994148301646628366790717694293041434182630011077334352719269263761494496882118644257389885125823449083287227106328579177772263820678648398781156184937597385122805267481899630004624862600362468397455444057642301187606540252986240745654328390755251445261021822285103821331300512784838951388645011045257199293185864114573594668293781183522040031292777871214185952278264503754568481305638434184883579511439094263902591854251540716204477810751101053270928901581191641518896195429233701160315786438851935466830174432734874590170480940251966889512824635559459222907513286570455184323010620491302 j.val
  caps := ![cap_adv330B3Span2p38_0_0,cap_adv330B3Span2p38_0_1,cap_adv330B3Span2p38_0_2,cap_adv330B3Span2p38_0_3,cap_adv330B3Span2p38_0_4,cap_adv330B3Span2p38_0_5,cap_adv330B3Span2p38_0_6,cap_adv330B3Span2p38_0_7,cap_adv330B3Span2p38_0_8]
  extra := asRow 0 0

private def leaf_adv330B3Span2p38_0_0 : ReplayLeaf 81 9 := (decodeReplayLeaf 11 284728904669479638128545234753791696751382076137725214983639582420579954799478628097452467562355014933460521364294852988923679921367218788653488103145267444940201230592 (-110725063854422803683/25000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_1 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 882718002606745973005185899096044690909627522154076326326105658190173052042029767683928774601052006245160146929921154185526758678994379090663664176030999797116547833719663366377816269193886494126714674983939301562804581359037553151350326581252354 (-89761847187765569733/20000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_2 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2421468396098345448943304506483960402334770627576800291782722341971520453358873586660880316602803326901358234135722709262992038241953758526606289801426257154228082303597590470785759392822102040998850657456322575525057149218348246487675677015245056 (-2776955427307564743/625000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_3 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 1758865535820044524413057481344704543952596717830830422977234759312966698684663862306423370886852724210623409321294945268396302484387242539201197937713015460720331287763084158574379184857866344756418344273418589511274500494720339817037883098329219 (-1097086149042749639253/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_4 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 510032126945883118050995208908168342811084760421006864772159230003809858531271685471834617258041568042108267781339247567875970099123092614816698395850456563700118587985791488728363273626186664262579696145599689216068894775401315702314952249929857 (-113154185926303199241/25000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_5 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 1666395308903131644069226505380073513216886234059201779194871701816173381933281441045099004246538331510350824027293269611328721815912368772853780083272342786302743966119358005321433441651103047516503352573005466124957335806331456087768072813773061 (-1128129369608734318101/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_6 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 1413766199604466207366943264049583662504372013704822128040285315026762966846853891603770684498946517110299364766558675127572122058290274184062223775590245916930065779552716283527156846677477790213451545368819345518100241200539135577682603682767109 (-1127902159710796430049/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_7 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2541897190781421641896844732202711132522839371341780654604515406403066840417490015692109180741019268316582503711399363728947567619221351672397888823377549390693439797741841057297999305259098432810216342391921867378779906851328312174611405060669701 (-223489187061854580387/50000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_8 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 1138779081630765940775810885412880203347660927088901888715667877585964824533765997073369266946692832174113331886431216868964952192938010208097755138382611750406808602209630939461797243882298246159891159763512286673279283161729952348140121228472581 (-14062011026579106747/3125000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_9 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 805956211159404266801485486065174034749550068860569981011943286408890499705567183444622262156751148653352895532941620318776038786336057440656113561573173872864600289937557951530654758483661585200132795820439377575623883152890667869648460497322245 (-113044142036370764847/25000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_10 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 791341277962962999248127172607207945022862597601297160244435388181942654107829263775613147650239438756613570329123443794683639942871608152877089105449135519663286016536901441334478298594707551873620654523550300077653834429224509170702660571062533 (-2254092183376006510899/500000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_11 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 1417478772921560032751507498600388060691066055976130758953255252126457354759868460960566488872972646429060631605078408498464067590248919633427753517793088167114406745984671983437596173209782191505473586301184677450794536060271733292539313684185348 (-564987046735961539023/125000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_12 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2250869148259105497001116088030331011248941560047499650951833238719379988674511202516152037796668094535499528003971076273283755610516657127592270754397144739705779844392499932616269321535723223083332059278440298206566261470221380448456735441518848 (-2262182869122505113/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_13 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2443250298745151936326648254243930485793747678580219462915779862449921408684468996876827425603322380313679116094850456310330988830841625809714178221619702342513400894243244963823255756569999511864997579065945641307673485259372998126093351924449536 (-225284226510083196783/50000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_14 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 1382794548863376538539832853049560934233279143658714008072420039269555308307679899289785679932413206952156339241508812408310145269208625378514643642126965715293048075373985869198887037611562102001170332017156671015980088734061538543419438979670272 (-281299959424575444369/62500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_15 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 1816962356710912642432924855337512452766398625611245108564537709754413035199518576530485266185644895850409556547883436092948898139413363046357923782676255959995344076370322703084789743865771260743979782792264471580911032859509538828378469471060226 (-1117266294199544612079/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_16 : ReplayLeaf 81 9 := (decodeReplayLeaf 15 597082385096315824454976199628131202490302241151530812141954408584514935724633223974832873405975750770402748433368478689339667190878282873184239288135605860058577159813679249456377824965276953134536301260131769265483352996544577666 (-560246253039393798399/125000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_17 : ReplayLeaf 81 9 := (decodeReplayLeaf 13 35171898711458737876379317187954783744907048650108857476697451527553708996816362402099036160169646326440863397367650242932314431456731267787577556572551204536046890544152567099711537259723677909352709 (-1096061027839297789707/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_0_18 : ReplayLeaf 81 9 := (decodeReplayLeaf 11 1231953356517864715688552145196074572010922270037300337163788230213549657878951934853184875495137420855322962899184615149945163823357685277754221927416818675973838831877 (-550558985515720896009/125000000000000000000:ℚ) true)

private def tree_adv330B3Span2p38_0 : ChartTree 81 9 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B3Span2p38_0_0)
          (.leaf leaf_adv330B3Span2p38_0_1))
        (.split 0 false
          (.leaf leaf_adv330B3Span2p38_0_2)
          (.leaf leaf_adv330B3Span2p38_0_3)))
      (.split 0 false
        (.leaf leaf_adv330B3Span2p38_0_4)
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B3Span2p38_0_5)
              (.leaf leaf_adv330B3Span2p38_0_6))
            (.split 2 false
              (.leaf leaf_adv330B3Span2p38_0_7)
              (.leaf leaf_adv330B3Span2p38_0_8)))
          (.split 2 false
            (.leaf leaf_adv330B3Span2p38_0_9)
            (.leaf leaf_adv330B3Span2p38_0_10)))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv330B3Span2p38_0_11)
        (.split 0 false
          (.split 2 false
            (.leaf leaf_adv330B3Span2p38_0_12)
            (.split 2 true
              (.leaf leaf_adv330B3Span2p38_0_13)
              (.leaf leaf_adv330B3Span2p38_0_14)))
          (.leaf leaf_adv330B3Span2p38_0_15)))
      (.split 0 false
        (.leaf leaf_adv330B3Span2p38_0_16)
        (.split 1 false
          (.leaf leaf_adv330B3Span2p38_0_17)
          (.leaf leaf_adv330B3Span2p38_0_18))))

private theorem support_adv330B3Span2p38_0 : ∀ j, ((model_adv330B3Span2p38_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p38_0_0_valid : leaf_adv330B3Span2p38_0_0.Valid model_adv330B3Span2p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B3Span2p38_0_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_1_valid : leaf_adv330B3Span2p38_0_1.Valid model_adv330B3Span2p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B3Span2p38_0_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_2_valid : leaf_adv330B3Span2p38_0_2.Valid model_adv330B3Span2p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B3Span2p38_0_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_3_valid : leaf_adv330B3Span2p38_0_3.Valid model_adv330B3Span2p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B3Span2p38_0_3 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_4_valid : leaf_adv330B3Span2p38_0_4.Valid model_adv330B3Span2p38_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_adv330B3Span2p38_0_4 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_5_valid : leaf_adv330B3Span2p38_0_5.Valid model_adv330B3Span2p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv330B3Span2p38_0_5 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_6_valid : leaf_adv330B3Span2p38_0_6.Valid model_adv330B3Span2p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B3Span2p38_0_6 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_7_valid : leaf_adv330B3Span2p38_0_7.Valid model_adv330B3Span2p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false false) leaf_adv330B3Span2p38_0_7 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_8_valid : leaf_adv330B3Span2p38_0_8.Valid model_adv330B3Span2p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false true) leaf_adv330B3Span2p38_0_8 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_9_valid : leaf_adv330B3Span2p38_0_9.Valid model_adv330B3Span2p38_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_adv330B3Span2p38_0_9 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_10_valid : leaf_adv330B3Span2p38_0_10.Valid model_adv330B3Span2p38_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_adv330B3Span2p38_0_10 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_11_valid : leaf_adv330B3Span2p38_0_11.Valid model_adv330B3Span2p38_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv330B3Span2p38_0_11 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_12_valid : leaf_adv330B3Span2p38_0_12.Valid model_adv330B3Span2p38_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_adv330B3Span2p38_0_12 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_13_valid : leaf_adv330B3Span2p38_0_13.Valid model_adv330B3Span2p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true false) leaf_adv330B3Span2p38_0_13 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_14_valid : leaf_adv330B3Span2p38_0_14.Valid model_adv330B3Span2p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true true) leaf_adv330B3Span2p38_0_14 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_15_valid : leaf_adv330B3Span2p38_0_15.Valid model_adv330B3Span2p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B3Span2p38_0_15 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_16_valid : leaf_adv330B3Span2p38_0_16.Valid model_adv330B3Span2p38_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false false) leaf_adv330B3Span2p38_0_16 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_17_valid : leaf_adv330B3Span2p38_0_17.Valid model_adv330B3Span2p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_adv330B3Span2p38_0_17 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_0_18_valid : leaf_adv330B3Span2p38_0_18.Valid model_adv330B3Span2p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false true) leaf_adv330B3Span2p38_0_18 (by decide +kernel)

private theorem valid_adv330B3Span2p38_0 : tree_adv330B3Span2p38_0.Valid model_adv330B3Span2p38_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B3Span2p38_0_0_valid,leaf_adv330B3Span2p38_0_1_valid⟩,⟨leaf_adv330B3Span2p38_0_2_valid,leaf_adv330B3Span2p38_0_3_valid⟩⟩,⟨leaf_adv330B3Span2p38_0_4_valid,⟨⟨⟨leaf_adv330B3Span2p38_0_5_valid,leaf_adv330B3Span2p38_0_6_valid⟩,⟨leaf_adv330B3Span2p38_0_7_valid,leaf_adv330B3Span2p38_0_8_valid⟩⟩,⟨leaf_adv330B3Span2p38_0_9_valid,leaf_adv330B3Span2p38_0_10_valid⟩⟩⟩⟩,⟨⟨leaf_adv330B3Span2p38_0_11_valid,⟨⟨leaf_adv330B3Span2p38_0_12_valid,⟨leaf_adv330B3Span2p38_0_13_valid,leaf_adv330B3Span2p38_0_14_valid⟩⟩,leaf_adv330B3Span2p38_0_15_valid⟩⟩,⟨leaf_adv330B3Span2p38_0_16_valid,⟨leaf_adv330B3Span2p38_0_17_valid,leaf_adv330B3Span2p38_0_18_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B3Span2p38_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p38_0.orders model_adv330B3Span2p38_0.signs := by
    simpa only [model_adv330B3Span2p38_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p38_0.orders model_adv330B3Span2p38_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p38_0.orders model_adv330B3Span2p38_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p38_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p38_0_0_valid
    · exact cap_adv330B3Span2p38_0_1_valid
    · exact cap_adv330B3Span2p38_0_2_valid
    · exact cap_adv330B3Span2p38_0_3_valid
    · exact cap_adv330B3Span2p38_0_4_valid
    · exact cap_adv330B3Span2p38_0_5_valid
    · exact cap_adv330B3Span2p38_0_6_valid
    · exact cap_adv330B3Span2p38_0_7_valid
    · exact cap_adv330B3Span2p38_0_8_valid
  have hExtra : model_adv330B3Span2p38_0.extra.eval (chartPoint p X)≤model_adv330B3Span2p38_0.extra.bound := by
    simp only [model_adv330B3Span2p38_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p38_0.signs i (model_adv330B3Span2p38_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p38_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p38_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p38_0 valid_adv330B3Span2p38_0
private def model_adv330B3Span2p38_1 : ChartReplay 64 27 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 403126460813859802639102442427650461160490713739234395443415914222467688071162353819244927457930250879469834371452391563098027579465888554118205421704808047251125301219594122514289082295990240331671077249430368781230671518406814382124971545040308465514705535343459378855216368220079566767002781512830204625730209003756241926000900472979262354453445276981275578984693411394857499720938387693848887974228529025866025758891252597259160652423818287281918719801577538867580885973856596429451726794446754597584670225554469061846374911842173464298376142528540925771903812279344587238213260412217647462536098951321184917674929851534620714105612254134819488859437823703977667173556332277105049373727359436475 j.val
  caps := ![cap_adv330B3Span2p38_0_0,cap_adv330B3Span2p38_0_1,cap_adv330B3Span2p38_0_2,cap_adv330B3Span2p38_0_3,cap_adv330B3Span2p38_0_4,cap_adv330B3Span2p38_0_7,cap_adv330B3Span2p38_0_6,cap_adv330B3Span2p38_0_5,cap_adv330B3Span2p38_0_8]
  extra := asRow 0 0

private def leaf_adv330B3Span2p38_1_0 : ReplayLeaf 27 9 := (decodeReplayLeaf 13 6423923526292286741405315077479767163266694779956571228137722435841683717589718739430464545064148519883358413232805238383119911126418819621658234576540988502736631574559457999574963299627469638697216 (-218600714673396884643/50000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_1_1 : ReplayLeaf 27 9 := (decodeReplayLeaf 16 3367915971975691885929480388323205510420460433044842470199674089195975341453403272554342577850622650745642937407988210720967467028046892036631696919604673937577211833389068629954971773325290844224475592172819647094856053422889788045296721663590656 (-2178478730878227/500000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_1_2 : ReplayLeaf 27 9 := (decodeReplayLeaf 16 2308933931424377397193742758412994893569700181357133190958094049326935447550685586382454570170255242586534348310170730272116164899196168404429927474826456402442734946372929691945811551368369735077039962643351496711771701086826371139177107021615234 (-44417439417887169/10000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_1_3 : ReplayLeaf 27 9 := (decodeReplayLeaf 16 1031699703936178612424144101478492655475267581240748223625715172574975780869481854112273471061435998483912875453503197258407910621702157688275736684851785174201504939668367250105470862716250030978222246258706501449729910956005220642023955984015621 (-561923183259710876721/125000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_1_4 : ReplayLeaf 27 9 := (decodeReplayLeaf 16 2715728654429275464980233078657207848967193482975442735967440508903469929003835100012113426342714665725620182737156589067583161937762659910859724916696323967594204415506824482342825020652654158986220834062678645360863979119400581434255497118789893 (-45158984402112023361/10000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_1_5 : ReplayLeaf 27 9 := (decodeReplayLeaf 16 989110236204639108234331653079264718488960759070461181986371715507200577171955681089297830151963809697433865818768273768294601050968037388868652460493308380258836671684870423686950313506574434682502454024268100073161762405308354868625505480929542 (-218284936543605519057/50000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_1_6 : ReplayLeaf 27 9 := (decodeReplayLeaf 16 2721892217942148376606968757999821680952238203566598199667076315855291909908082170350559027141487962955105313282884140755013324281257140326043298841237293080667340466968225631096092672042472066989400088257698708680093196674694753944882299609776390 (-221750095231981869/50000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_1_7 : ReplayLeaf 27 9 := (decodeReplayLeaf 13 20124454500204493016010705145458805751606302591139677135005942207584537898002068331279347755720895423598504425886309218168762333274108552290328945750584172535852449572684506861568574961560011194466565 (-111554248163431507281/25000000000000000000:ℚ) true)

private def tree_adv330B3Span2p38_1 : ChartTree 27 9 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv330B3Span2p38_1_0)
          (.leaf leaf_adv330B3Span2p38_1_1))
        (.leaf leaf_adv330B3Span2p38_1_2))
      (.split 1 false
        (.leaf leaf_adv330B3Span2p38_1_3)
        (.leaf leaf_adv330B3Span2p38_1_4)))
    (.split 0 false
      (.split 1 false
        (.leaf leaf_adv330B3Span2p38_1_5)
        (.leaf leaf_adv330B3Span2p38_1_6))
      (.leaf leaf_adv330B3Span2p38_1_7))

private theorem support_adv330B3Span2p38_1 : ∀ j, ((model_adv330B3Span2p38_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p38_1_0_valid : leaf_adv330B3Span2p38_1_0.Valid model_adv330B3Span2p38_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv330B3Span2p38_1_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_1_1_valid : leaf_adv330B3Span2p38_1_1.Valid model_adv330B3Span2p38_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv330B3Span2p38_1_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_1_2_valid : leaf_adv330B3Span2p38_1_2.Valid model_adv330B3Span2p38_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv330B3Span2p38_1_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_1_3_valid : leaf_adv330B3Span2p38_1_3.Valid model_adv330B3Span2p38_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv330B3Span2p38_1_3 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_1_4_valid : leaf_adv330B3Span2p38_1_4.Valid model_adv330B3Span2p38_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv330B3Span2p38_1_4 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_1_5_valid : leaf_adv330B3Span2p38_1_5.Valid model_adv330B3Span2p38_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_adv330B3Span2p38_1_5 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_1_6_valid : leaf_adv330B3Span2p38_1_6.Valid model_adv330B3Span2p38_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_adv330B3Span2p38_1_6 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_1_7_valid : leaf_adv330B3Span2p38_1_7.Valid model_adv330B3Span2p38_1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) leaf_adv330B3Span2p38_1_7 (by decide +kernel)

private theorem valid_adv330B3Span2p38_1 : tree_adv330B3Span2p38_1.Valid model_adv330B3Span2p38_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B3Span2p38_1_0_valid,leaf_adv330B3Span2p38_1_1_valid⟩,leaf_adv330B3Span2p38_1_2_valid⟩,⟨leaf_adv330B3Span2p38_1_3_valid,leaf_adv330B3Span2p38_1_4_valid⟩⟩,⟨⟨leaf_adv330B3Span2p38_1_5_valid,leaf_adv330B3Span2p38_1_6_valid⟩,leaf_adv330B3Span2p38_1_7_valid⟩⟩

theorem middlePrimal_replay_adv330B3Span2p38_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p38_1.orders model_adv330B3Span2p38_1.signs := by
    simpa only [model_adv330B3Span2p38_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p38_1.orders model_adv330B3Span2p38_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p38_1.orders model_adv330B3Span2p38_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p38_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p38_0_0_valid
    · exact cap_adv330B3Span2p38_0_1_valid
    · exact cap_adv330B3Span2p38_0_2_valid
    · exact cap_adv330B3Span2p38_0_3_valid
    · exact cap_adv330B3Span2p38_0_4_valid
    · exact cap_adv330B3Span2p38_0_7_valid
    · exact cap_adv330B3Span2p38_0_6_valid
    · exact cap_adv330B3Span2p38_0_5_valid
    · exact cap_adv330B3Span2p38_0_8_valid
  have hExtra : model_adv330B3Span2p38_1.extra.eval (chartPoint p X)≤model_adv330B3Span2p38_1.extra.bound := by
    simp only [model_adv330B3Span2p38_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p38_1.signs i (model_adv330B3Span2p38_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p38_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p38_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p38_1 valid_adv330B3Span2p38_1
private def model_adv330B3Span2p38_2 : ChartReplay 64 72 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2371620213851835138902896737606599150632205659791129762435914557820017907776428271265759566775747274348992094528282502654447862001253984754497891350630676795590084966825633330914824038790215998195652996362254376344724273283715818675568240532831363809324479729562645188215227469337427792781726080443909734769195285996321662520376462735033707490592837000606533313489744636829320328953845237412801581190907415100982759885985335747717037924311867005434467184057469470555812758358435523430193990532582833801695141271057977963333280956157013448334160155503309979574398315503966555525274998739472204568340708338608480395657451282070871925324500918505126608926494254900484804255946805335146233205204133946331711583160601684863611760127693479248725228420144818051417314728280420840758839413528683751089967730884044886075193171292594420093546495018971176638757544504440899985134550786751429749720595998428335489197736163493360736449367153608778364526427205164456936890061898064723733262937914693715526479577567233359136479791210801610277721654985228663848514085274463262133644009302402745067400049951925303854096188613800036567399722811851277691198189991241404439170846892837594708622428634330466188778514685437518560806257677135335235288253195276746087751559755113921677848851018794715802935534931061880614537151642330974821766023016208146935643966912011409269201280994944141803388777911137698208819162490391898912720535461063249222064234782816422574332274112808659561049338546751468841788046446665138839228092971928830042768656861973979450046930476915572923170308629082381084498431140088507847750542881402351680506455823924027683983055609928425970933505733507230408760065078151184820165142532931457611684942154755475873351182197204303613037820735365490035441340761410838982420358740728289673307343248741577195801083351680991656742674407718943722293693307325250046654706423 j.val
  caps := ![cap_adv330B3Span2p38_0_0,cap_adv330B3Span2p38_0_6,cap_adv330B3Span2p38_0_2,cap_adv330B3Span2p38_0_3,cap_adv330B3Span2p38_0_4,cap_adv330B3Span2p38_0_8,cap_adv330B3Span2p38_0_5,cap_adv330B3Span2p38_0_7,cap_adv330B3Span2p38_0_1]
  extra := asRow 0 0

private def leaf_adv330B3Span2p38_2_0 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 477119797488579994373479858421602016738952088082091035814138029850859582417635153376785767721595665151205677857737571286412765868523123480907810839258203906161653055482517885313778922198625013491903710566912819805760340027693178078578683652571392 (-8726867746045923/2000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_2_1 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3539170795030796659453148834509855937982656878021395400614478936456991314540687702244266427668059989183304226280818848813507676069531529707869350683071653659892003798040233758212209274718419746196446910514670585765298305830238281870124651154079874 (-6962350689545619/1562500000000000:ℚ) true)
private def leaf_adv330B3Span2p38_2_2 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 1760548454103336428811599300588254388132528344210533715519146712819225938067311799589645032401959511761115514873995963940581988166363228480671284309676180396723812917519157216713628742356793537832333265395970956339902006910434692331314163704852609 (-21891789656337179979/5000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_2_3 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3120592101660186126529852520703134308677256599103282419382161647288194108080575033976813014422961731589890057805439539625816244595788606413454156876287241611966114582625537680644513462553865301395020178972992590210809563973133475307812523607032065 (-218859328575552807/50000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_2_4 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 2498329322166513897146705815530265849026260042711384851993693447061570628707516326102591505863409837450990243388213639716934766030516873940921276011008115607663251209592288538646762630550552370519253548003171353297250886087196969154443430966821121 (-111443872338771273/25000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_2_5 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 1941865310937656414716839142501149455655097614456966858388090793659954255935305527796527261270882925400015281466390709879242174787151212295372304554400926149318181721250541703443736388993190168386901802870206661436244820923441333798306407919878401 (-1116547924827237/250000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_2_6 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 2077483712264175866598038124314605974112686406859990523390528365460906285746775614834980314570548857703968064395220410945611721268992892779460227077946577325670249327207416437584959215265793258862415198785150169863318856249959280818266104208793857 (-109988417941379803827/25000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_2_7 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 876796805790348633620532721623049897165032001508030655407675789748628171796863282106735075096672281448712243510074822587814090094067198464477860658977416389459971813180889420967763760629571210454858663803837371935413488894568641768332229616353410 (-1125258936400872927081/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_2_8 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 1193903114149550911010483646906195472050786964898065633360121427424863819028120794940347841486464326417623293201924077578794001970860490284303621859921108693571619932460958980373441763898230440987681014741297900278220847074259318989141543947829506 (-219409198900272552843/50000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_2_9 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3502024120127026872168663207361638642601612128333568566036435272608143467639116926260544456508814937636959314442911157137683035641199554711788262219037528142884520462491531867890804126553932132919420140572289250435086349973702132485551173024055558 (-1095887930822286557523/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_2_10 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 2737701585270810737110425192776799556872461105006809736338550787710905540050201955277791622695033256427691664750450226860044006622910564170021662584356003758074752822266728882444617961730975272000841289382799226823643782821953655174293405679190278 (-433435700838290409/100000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_2_11 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 2052686903357247269076799383194577160596197036938938841492742956168273762028220459125845953269622571467038405044998118888243378070825600156883712861548128303487350132838371458260922044376804274546756592571365901334846054032454892453974693233901698 (-22604429044982296437/5000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_2_12 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 457223093594151254933522252410981699610339397806655983878310607703997913383212475036525413975911839188077840105141006259838536321847384904617522904026604350591698189385049206102626341517206982922293454160137778319027357148480833322260566767534338 (-113157520615265702967/25000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_2_13 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 2366671096286772059447603084694186449433249730977557439906113781624904937736710089230772029163664466062286494756763503222504983622737716156740423286417467172708221137164735083543332265634374394069383079932538760822603166402795538137719719056994566 (-547809613720622928183/125000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p38_2_14 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 1303442858935213506356693456511881854070272156620942032954537460485891009217374089812211720714273439830961578679547978047870014264943166593054201012584646565343174477469742486717608471143440075175849542392327712087657795586277097915675070614700294 (-552132403495490379/125000000000000000:ℚ) true)

private def tree_adv330B3Span2p38_2 : ChartTree 72 9 :=
  .split 0 false
    (.split 2 false
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv330B3Span2p38_2_0)
            (.leaf leaf_adv330B3Span2p38_2_1))
          (.leaf leaf_adv330B3Span2p38_2_2))
        (.leaf leaf_adv330B3Span2p38_2_3))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv330B3Span2p38_2_4)
          (.leaf leaf_adv330B3Span2p38_2_5))
        (.leaf leaf_adv330B3Span2p38_2_6)))
    (.split 2 false
      (.split 1 true
        (.split 0 true
          (.split 2 true
            (.leaf leaf_adv330B3Span2p38_2_7)
            (.leaf leaf_adv330B3Span2p38_2_8))
          (.split 2 true
            (.leaf leaf_adv330B3Span2p38_2_9)
            (.leaf leaf_adv330B3Span2p38_2_10)))
        (.leaf leaf_adv330B3Span2p38_2_11))
      (.split 0 true
        (.leaf leaf_adv330B3Span2p38_2_12)
        (.split 2 true
          (.leaf leaf_adv330B3Span2p38_2_13)
          (.leaf leaf_adv330B3Span2p38_2_14))))

private theorem support_adv330B3Span2p38_2 : ∀ j, ((model_adv330B3Span2p38_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p38_2_0_valid : leaf_adv330B3Span2p38_2_0.Valid model_adv330B3Span2p38_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv330B3Span2p38_2_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_2_1_valid : leaf_adv330B3Span2p38_2_1.Valid model_adv330B3Span2p38_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv330B3Span2p38_2_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_2_2_valid : leaf_adv330B3Span2p38_2_2.Valid model_adv330B3Span2p38_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B3Span2p38_2_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_2_3_valid : leaf_adv330B3Span2p38_2_3.Valid model_adv330B3Span2p38_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B3Span2p38_2_3 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_2_4_valid : leaf_adv330B3Span2p38_2_4.Valid model_adv330B3Span2p38_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_adv330B3Span2p38_2_4 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_2_5_valid : leaf_adv330B3Span2p38_2_5.Valid model_adv330B3Span2p38_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true true) leaf_adv330B3Span2p38_2_5 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_2_6_valid : leaf_adv330B3Span2p38_2_6.Valid model_adv330B3Span2p38_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_adv330B3Span2p38_2_6 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_2_7_valid : leaf_adv330B3Span2p38_2_7.Valid model_adv330B3Span2p38_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false) leaf_adv330B3Span2p38_2_7 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_2_8_valid : leaf_adv330B3Span2p38_2_8.Valid model_adv330B3Span2p38_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_adv330B3Span2p38_2_8 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_2_9_valid : leaf_adv330B3Span2p38_2_9.Valid model_adv330B3Span2p38_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false) leaf_adv330B3Span2p38_2_9 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_2_10_valid : leaf_adv330B3Span2p38_2_10.Valid model_adv330B3Span2p38_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true) leaf_adv330B3Span2p38_2_10 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_2_11_valid : leaf_adv330B3Span2p38_2_11.Valid model_adv330B3Span2p38_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true) leaf_adv330B3Span2p38_2_11 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_2_12_valid : leaf_adv330B3Span2p38_2_12.Valid model_adv330B3Span2p38_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) leaf_adv330B3Span2p38_2_12 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_2_13_valid : leaf_adv330B3Span2p38_2_13.Valid model_adv330B3Span2p38_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) leaf_adv330B3Span2p38_2_13 (by decide +kernel)
private theorem leaf_adv330B3Span2p38_2_14_valid : leaf_adv330B3Span2p38_2_14.Valid model_adv330B3Span2p38_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p38_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) leaf_adv330B3Span2p38_2_14 (by decide +kernel)

private theorem valid_adv330B3Span2p38_2 : tree_adv330B3Span2p38_2.Valid model_adv330B3Span2p38_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv330B3Span2p38_2_0_valid,leaf_adv330B3Span2p38_2_1_valid⟩,leaf_adv330B3Span2p38_2_2_valid⟩,leaf_adv330B3Span2p38_2_3_valid⟩,⟨⟨leaf_adv330B3Span2p38_2_4_valid,leaf_adv330B3Span2p38_2_5_valid⟩,leaf_adv330B3Span2p38_2_6_valid⟩⟩,⟨⟨⟨⟨leaf_adv330B3Span2p38_2_7_valid,leaf_adv330B3Span2p38_2_8_valid⟩,⟨leaf_adv330B3Span2p38_2_9_valid,leaf_adv330B3Span2p38_2_10_valid⟩⟩,leaf_adv330B3Span2p38_2_11_valid⟩,⟨leaf_adv330B3Span2p38_2_12_valid,⟨leaf_adv330B3Span2p38_2_13_valid,leaf_adv330B3Span2p38_2_14_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B3Span2p38_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p38_2.orders model_adv330B3Span2p38_2.signs := by
    simpa only [model_adv330B3Span2p38_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p38_2.orders model_adv330B3Span2p38_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p38_2.orders model_adv330B3Span2p38_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p38_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p38_0_0_valid
    · exact cap_adv330B3Span2p38_0_6_valid
    · exact cap_adv330B3Span2p38_0_2_valid
    · exact cap_adv330B3Span2p38_0_3_valid
    · exact cap_adv330B3Span2p38_0_4_valid
    · exact cap_adv330B3Span2p38_0_8_valid
    · exact cap_adv330B3Span2p38_0_5_valid
    · exact cap_adv330B3Span2p38_0_7_valid
    · exact cap_adv330B3Span2p38_0_1_valid
  have hExtra : model_adv330B3Span2p38_2.extra.eval (chartPoint p X)≤model_adv330B3Span2p38_2.extra.bound := by
    simp only [model_adv330B3Span2p38_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p38_2.signs i (model_adv330B3Span2p38_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p38_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p38_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p38_2 valid_adv330B3Span2p38_2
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
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,false],![true,true,true]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B3Span2p38_0 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p38_1 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p38_2 p ha hb X h

#print axioms solution
