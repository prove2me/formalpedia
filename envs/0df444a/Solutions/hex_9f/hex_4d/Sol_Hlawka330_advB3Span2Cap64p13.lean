-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:19:01.70714+00:00
-- url     : https://prove2.me/submissions/fbfaf76d-7760-4bf0-9c62-214dfffab51e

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
private def cap_Hlawka330_advB3Span2Cap64p13_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p13_0_0_valid : cap_Hlawka330_advB3Span2Cap64p13_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p13_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p13_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p13_0_1_valid : cap_Hlawka330_advB3Span2Cap64p13_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p13_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p13_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p13_0_2_valid : cap_Hlawka330_advB3Span2Cap64p13_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p13_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p13_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p13_0_3_valid : cap_Hlawka330_advB3Span2Cap64p13_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p13_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p13_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p13_0_4_valid : cap_Hlawka330_advB3Span2Cap64p13_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p13_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p13_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p13_0_5_valid : cap_Hlawka330_advB3Span2Cap64p13_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p13_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p13_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p13_0_6_valid : cap_Hlawka330_advB3Span2Cap64p13_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p13_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p13_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p13_0_7_valid : cap_Hlawka330_advB3Span2Cap64p13_0_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p13_0_7) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p13_0 : ChartReplay 64 57 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 151296711183224213840776477413936014809843476906608781578764837776761054706694652640222506341009637960136369043703458394152198232058251249738281883187431051150947295118190295008925177233748913808241806505656102036164135422393692219421661004610815622084981447704164270022794349497376115054206239992437598145243711194512270244916752716703751513324842339574188424381771540698269148806955938787845271125999007364193896277775559935189304732081328352523117129961186228186260713343297162411184392718942533351029246372083261166559114928064793975637723706868129387326223442690419108940034030809499993232150549363845488357173585793962858294332528288820782639680634120896930912459420690484503187028373332785896530671652379910241111189397180406080004426187364200783306320742081510226755516377829690012901365083383086836343668033182697661553781545656877678980851296079143190441867122416408273423208593888867439161841246030749130336956282857174251802563426755373529379471272032335871961126597297968085498757246904697576261790916834584927764015967003199854851260521831631594532519871486399994748973437868613654961337194070578341017896797029045401624090476589221358682470814260826635259682057467342591157566473343994818604037952031368749615047844477627846458365483829344117177783248381414802924570503015929498720949626140381990989019636792312542409729939209958483222210433530297031082211896559069327596509805522273056416345972387429488558803105112767583872543408177424942778300667927689993177 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p13_0_0,cap_Hlawka330_advB3Span2Cap64p13_0_1,cap_Hlawka330_advB3Span2Cap64p13_0_2,cap_Hlawka330_advB3Span2Cap64p13_0_3,cap_Hlawka330_advB3Span2Cap64p13_0_4,cap_Hlawka330_advB3Span2Cap64p13_0_5,cap_Hlawka330_advB3Span2Cap64p13_0_6,cap_Hlawka330_advB3Span2Cap64p13_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p13_0_0 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 219063080723139025767609964167840258728501365056054902014726866206900733703823902527176258765881862120485921526453452598901115101755981007523090163424313560904044503462712803413390046996165271076659791916819312308837141088908754073263027464827136 (-220862270885442802347/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_0_1 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 534854383704768182206943907865871729436792105600388243343032433523481147315473046441228910958799812788480939738420286378961573218001736368448853421859427418364356821561231341732325514857552192226733165408818611317489035141310854524941953903730817 (-438906816795133269093/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_0_2 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 730637940649054649644505070785296441563818938528900747528549269614192651390817472733945154919587448210140021213926259549457546265969355997435600922697422770451154177342464400114057251218062775282490012962895925658179266288173852081047565111996675 (-2245154125581861509637/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_0_3 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 1630639097337137513304893070571830970823168805788560980123558615312231577034916947265032523126717458787981633361822494798132589831504680914124212715239467370835114264732244747562134318855022260563945008360411903935336961737734821740316895507210500 (-2221909432590653283381/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_0_4 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 1323352612342263460612893620447543254215219869873567964024985534440608091280127177674448218170888131401054187903865989264549390832005533694170420818734139420236729556238500244293760702606335785874563227583724487758315374069906522697000735586083076 (-1120559086607422579359/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_0_5 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 979089955656422987818469131465840480638598120397453833903411215544670841492374309486238563477933246545465028602956337127649565446411785097376801603719269995173108880963101757626304328217115364151644578646924970344326892480285851789910499987579014 (-2175866559786511467/488281250000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_0_6 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 271572392035498430299401730533204818388199986198436608637083236922559024805913337121067088192249412873368845644112605347491560548041505877404722856358741841476559238451249917515125838692827088165273084012055859064722558012145999789320286762483841 (-22545096743076771/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_0_7 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3489400891585369346776246112235925226244922366771121599536351422291357516044495682799649693044197727809086134250770803764690180590225017171992585531302523239264080118249663425997204611401009231971401206961376101659786691413494002451268541180752133 (-502372185336481855107/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_0_8 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 1089628417931929815204857401005016066836617750876872000848647984913759984853226845191000697287087497227127598948164140419794495682325836399878807583463213574527842092144325861718389414283605574546526983818610887464471996016363559101341079760822531 (-223757001053470241127/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_0_9 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 1210848648624940072425566195060026764877213424756075682535688554557674417683120041918297741485261476544347039066854386067944972344066777126208254049489787232785250829487249369050478432258737276018372951451139057063578431811608150106152820506046724 (-563741986262808360267/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_0_10 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3377208735683577238049402054465968300898322915616221724190750310018848351939754279161285271042205826895437408049371648970087380561779338479541880656013217240269313631638980736979530171600722339624981212426842920622475913364861232531021616152965380 (-972439556172218335989/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_0_11 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 523944183699076450037305377541760255190668779065368966529359828697571141850859288962433396796870026602925274299940175689246708183176947764111915044739739854295511209333471419023503373095378294804688964393031227415401270441175977243866270803075587 (-2252815290820778090961/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_0_12 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 466344416399703357011092600302572153400957027173102360644596892240025560947409302261211154656077277110896197287033768607252112634105320790196946034877721145706992071695558687531902616595808088171454777017735611609353191422888692452184907620585987 (-112589032034287533459/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_0_13 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 1629142675082514798741002173618603370109593674844047176682795240306100171746792562301465291451100236414986880327679213637996957061825501519495280959392390250741110474770655333272432027057775929426993227897603804598324308816953838775661999613248004 (-224220469572963105219/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_0_14 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 1452150546546544557799386650610924654490771888550499410869582267981285932106327893520117795365969540009130486200790460782352136796682331280190602306078565984657135601849645461040135851853201248650124526704168083342111631053991789611598859534528646 (-112421646781914796533/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p13_0 : ChartTree 57 8 :=
  .split 1 false
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 0 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p13_0_0)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p13_0_1))
          (.split 0 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p13_0_2)
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p13_0_3)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p13_0_4))))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p13_0_5))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p13_0_6)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p13_0_7))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p13_0_8)
          (.split 1 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p13_0_9)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p13_0_10)))))
    (.split 2 true
      (.split 1 true
        (.split 2 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p13_0_11)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p13_0_12))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p13_0_13))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p13_0_14))

private theorem support_Hlawka330_advB3Span2Cap64p13_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p13_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p13_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p13_0_0.Valid model_Hlawka330_advB3Span2Cap64p13_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p13_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p13_0_1.Valid model_Hlawka330_advB3Span2Cap64p13_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p13_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p13_0_2.Valid model_Hlawka330_advB3Span2Cap64p13_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p13_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p13_0_3.Valid model_Hlawka330_advB3Span2Cap64p13_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p13_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p13_0_4.Valid model_Hlawka330_advB3Span2Cap64p13_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p13_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p13_0_5.Valid model_Hlawka330_advB3Span2Cap64p13_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p13_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p13_0_6.Valid model_Hlawka330_advB3Span2Cap64p13_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p13_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p13_0_7.Valid model_Hlawka330_advB3Span2Cap64p13_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p13_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p13_0_8.Valid model_Hlawka330_advB3Span2Cap64p13_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p13_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p13_0_9.Valid model_Hlawka330_advB3Span2Cap64p13_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p13_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p13_0_10.Valid model_Hlawka330_advB3Span2Cap64p13_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p13_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p13_0_11.Valid model_Hlawka330_advB3Span2Cap64p13_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p13_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p13_0_12.Valid model_Hlawka330_advB3Span2Cap64p13_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p13_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p13_0_13.Valid model_Hlawka330_advB3Span2Cap64p13_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p13_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_0_14_valid : leaf_Hlawka330_advB3Span2Cap64p13_0_14.Valid model_Hlawka330_advB3Span2Cap64p13_0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p13_0_14 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p13_0 : tree_Hlawka330_advB3Span2Cap64p13_0.Valid model_Hlawka330_advB3Span2Cap64p13_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p13_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p13_0_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p13_0_2_valid,⟨leaf_Hlawka330_advB3Span2Cap64p13_0_3_valid,leaf_Hlawka330_advB3Span2Cap64p13_0_4_valid⟩⟩⟩,leaf_Hlawka330_advB3Span2Cap64p13_0_5_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p13_0_6_valid,leaf_Hlawka330_advB3Span2Cap64p13_0_7_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p13_0_8_valid,⟨leaf_Hlawka330_advB3Span2Cap64p13_0_9_valid,leaf_Hlawka330_advB3Span2Cap64p13_0_10_valid⟩⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p13_0_11_valid,leaf_Hlawka330_advB3Span2Cap64p13_0_12_valid⟩,leaf_Hlawka330_advB3Span2Cap64p13_0_13_valid⟩,leaf_Hlawka330_advB3Span2Cap64p13_0_14_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p13_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p13_0.orders model_Hlawka330_advB3Span2Cap64p13_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p13_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p13_0.orders model_Hlawka330_advB3Span2Cap64p13_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p13_0.orders model_Hlawka330_advB3Span2Cap64p13_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p13_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p13_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p13_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p13_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p13_0.signs i (model_Hlawka330_advB3Span2Cap64p13_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p13_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p13_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p13_0 valid_Hlawka330_advB3Span2Cap64p13_0
private def model_Hlawka330_advB3Span2Cap64p13_1 : ChartReplay 64 10 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2889458890248504885493746939823342392800661918445879554993181939366095147388167128228764354017359863462500184179955531981250614024328845446458848281589918722131205878138905548079429213898750755270176483336230654287912964950985456285032803326161622105977336040 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p13_0_5,cap_Hlawka330_advB3Span2Cap64p13_0_0,cap_Hlawka330_advB3Span2Cap64p13_0_2,cap_Hlawka330_advB3Span2Cap64p13_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p13_1_0 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 3209187456830586906435360653082469328036590991859352173911178486537639950964335136311313867950128132324506896896943527700133338248915667842825163913902392299477673159227411258716724009630148840595980928647911665583247810652640878886409558067925248 (-2236684827181507628781/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_1_1 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 1995832859703238706476369150746852927754903476257595426081847038681500053737893898307704455946387962945295770749973722693518725753156032066058958374819991885793513227248473711040845788356533621512587327030147889453978129856385931618749616949412096 (-43052178532314051591/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_1_2 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 3243110250943783637627162259566363204160241458158144888683111533512773476929202593316988167403429108223326483290879373366014123807270246161628010691129898286275408078303534733683646751182276168073010293900128939521168911084140886988054827970158720 (-1100726918306150042043/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_1_3 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 1960234935339230707066991627273729299629770163101959711715402664156809620424245220717927707366552949692999730683337917448073762181124647769435660380153109365094791649198806244956388496991298108678388102157768279687657599944891590509768163572933123 (-563817325450541154783/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p13_1 : ChartTree 10 4 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p13_1_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p13_1_1))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p13_1_2))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p13_1_3)

private theorem support_Hlawka330_advB3Span2Cap64p13_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p13_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p13_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p13_1_0.Valid model_Hlawka330_advB3Span2Cap64p13_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p13_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p13_1_1.Valid model_Hlawka330_advB3Span2Cap64p13_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p13_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p13_1_2.Valid model_Hlawka330_advB3Span2Cap64p13_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p13_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p13_1_3.Valid model_Hlawka330_advB3Span2Cap64p13_1 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p13_1_3 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p13_1 : tree_Hlawka330_advB3Span2Cap64p13_1.Valid model_Hlawka330_advB3Span2Cap64p13_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p13_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p13_1_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p13_1_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p13_1_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p13_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p13_1.orders model_Hlawka330_advB3Span2Cap64p13_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p13_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p13_1.orders model_Hlawka330_advB3Span2Cap64p13_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p13_1.orders model_Hlawka330_advB3Span2Cap64p13_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p13_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p13_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p13_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p13_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p13_1.signs i (model_Hlawka330_advB3Span2Cap64p13_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p13_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p13_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p13_1 valid_Hlawka330_advB3Span2Cap64p13_1
private def model_Hlawka330_advB3Span2Cap64p13_2 : ChartReplay 64 10 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2871859166864868020409333779901650266790455555759750960796318161027825061567872233725370582989712478186804769061785537948331284570279661266958230361113522592184666136669724322029408874365031049519901560706007908801948302752083896997854422527204054469195673748 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p13_0_5,cap_Hlawka330_advB3Span2Cap64p13_0_0,cap_Hlawka330_advB3Span2Cap64p13_0_2,cap_Hlawka330_advB3Span2Cap64p13_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p13_2_0 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 3209831727678232543970680943882338118663051577043606122101936842128748508630811257663569673815528565768073900594712324700414318509478710897120310867425155565877502561184807699738087383863383955366362449125990725279985234896564886466630316174016768 (-2236688977253725907361/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_2_1 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 1722475081474985336299316767163381583983216611922130235924913694712792801274049976736823444189789303922894523511780855144272400465408966026360383158093979793228749015932894062957558106532559956602730966331932599469394467452595256365089361287622912 (-33558224108888853057/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_2_2 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 3241841713291791002312359352466446983663469093229500579543055667924620282119168606854411374658520861451019400831258266161458863868133952179883144857314684106462282600092381102119695445778156398756800081349569233555629491550822643121732269248254080 (-1100724183799924938483/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_2_3 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 1826340293884405308787876256928149256991288007620401969337676365081527598761684465664409878496463936567525014520087944228206679373507440312336886822973298239981863629217486245934840885793158140858040415726196725271510532205190087398380602204578307 (-1120485142271443126479/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p13_2 : ChartTree 10 4 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p13_2_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p13_2_1))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p13_2_2))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p13_2_3)

private theorem support_Hlawka330_advB3Span2Cap64p13_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p13_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p13_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p13_2_0.Valid model_Hlawka330_advB3Span2Cap64p13_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p13_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p13_2_1.Valid model_Hlawka330_advB3Span2Cap64p13_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p13_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p13_2_2.Valid model_Hlawka330_advB3Span2Cap64p13_2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p13_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p13_2_3.Valid model_Hlawka330_advB3Span2Cap64p13_2 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p13_2_3 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p13_2 : tree_Hlawka330_advB3Span2Cap64p13_2.Valid model_Hlawka330_advB3Span2Cap64p13_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p13_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p13_2_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p13_2_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p13_2_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p13_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p13_2.orders model_Hlawka330_advB3Span2Cap64p13_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p13_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p13_2.orders model_Hlawka330_advB3Span2Cap64p13_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p13_2.orders model_Hlawka330_advB3Span2Cap64p13_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p13_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p13_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p13_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p13_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p13_2.signs i (model_Hlawka330_advB3Span2Cap64p13_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p13_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p13_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p13_2 valid_Hlawka330_advB3Span2Cap64p13_2
private def model_Hlawka330_advB3Span2Cap64p13_3 : ChartReplay 64 102 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2143487463995341540594885067420146040770357675992859054046926098217229310717927083796268587969610927257689778986088789750329553663902286594866964279128244550071603328471448527720917967540878390145511211324243568418238767528779697198471658172944724186841272587745396766741651010614473942574527550001323645914895710388343746827318135955603486895328507079093129263871088800138594336481012643572518553910080776719993601945479956040603939918633756750583183919873930608247132645294106617276016185052470344253915355435405884784682967152866629550416332421245541548208423112713196342784463365563405105793418522509672902522037587757735136028012905814047904042349411345152245194682541788583368664434741973544175432962474127849278411308001666529892183915553299701155755561054947472864858068522529755573588973280679215987334850834572998862370016531519410641842429586426259885795696553460226354242754830287986148500986478744286786647376551513758623056478327688285028257992154887746394276778424911234675121449236231289753132842642297106239148323026242359930383071226836932582748772800318483339308037175510012161036448855145040981601328495810401178735416568617420443701714060094599761781879117582254714565846681415985689821721561130808132529481830535313385262389905166061142492543622931811689325488893489406573131977421319983682193994362171290661331779091506465872083078178631652969423391815959842153234083900574718092151730155862516286083796517304400991509431466101806715612702366428572575017901084629061469439697470141436101320103551982065887500759561873346923417690948975985704342393308015627403265788083948934100724469475210347741521898252654808576437224104887833658970318948521347655629090485931386253942786000026576682118554877381037331394600523012745285923447451754247222307596608842753403832959447227403980834358417972891911359686676219551959290042463338301865859029016421389038112732242970753640385120558510196241714350832679690267364457144324391794308060624534421526178849427564033902495828972568228020909953190808603210611159303421448800000155580160459378937468814041676798395776209923288160948977208712445311109195865913798102173411731364237836340737694580788905249057205930306899666198637742619905621965374648518283555758512026260065549805828468579127645268354098789311508678833861898127182554121094561004233995769232602950774682850985333495701676089874266742190015009666809181163425425714404982340487079263352186572566730986544489677622061128290824884628995003584994559626983524576762377436962506949387514468094379788067947061980635145205270455975662932237047931348498000055429213269372219046224457444317489895692648261977682907868192974454750 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p13_0_0,cap_Hlawka330_advB3Span2Cap64p13_0_5,cap_Hlawka330_advB3Span2Cap64p13_0_3,cap_Hlawka330_advB3Span2Cap64p13_0_1,cap_Hlawka330_advB3Span2Cap64p13_0_2,cap_Hlawka330_advB3Span2Cap64p13_0_4,cap_Hlawka330_advB3Span2Cap64p13_0_6,cap_Hlawka330_advB3Span2Cap64p13_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p13_3_0 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 198093660006820468600499586701928913713415979889432872770710341046904633117131472651258928382948555491112305642235014761084920419319340872496081702117964958183166913738968246173868721712355589191529190776114734971261946215832468374058987360391424 (-441670890936950149959/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_1 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 1170805216341780223092244572015845722948633392566507839567034947600681192451567043900449422717455157861799871717442225474538595831719849602367254303818225461499587059072266641466847201379632921740951750373943223283603120777964230201312264823435394 (-221369482062076190121/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_2 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 603502894637835336357860664036569378285787460169821810508826809254612777906755536504443156835221543122805576363968610548856092426096453778039584403805687155432475846823267736949423086074038531088919018459514315743855288793187568784572438163497219 (-2233308791239389026829/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_3 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 722620981687016762875184491299251292796072452185926013608643179989777859712383286436584260915982236432104829101083658593134520094832295977557863712199672288838435684864243377486218429506853213655481323902362357225240609093676368632072225941491842 (-2783590503038988381/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_4 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 649243207564361335152963636865874629720503967231071617823036015489741166045586696510066844866953384623269898957874951676786948072219170072693883803042047916582485178453990398709367635490621186315939143924820840862968094602321201352462464284586114 (-1127472034097353974813/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_5 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 873792500631296966307211512412164705576859718878987637265673081273639551521184141694168558482104063357300688323547088715340339248013015666613658708884742625828469709568831061647452033668395573424116612841391908675947349411709554084885099387564162 (-560366617082929253301/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_6 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 814040371204398276404218183654496365334202936399464854916412981734109428835250756191210283890070159193674242587859434170496348385932378248616276988948184863683180469206580711265237208460189889147731187575862954894760309048875553347885032195739778 (-2248549735652080415799/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_7 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 896905948457100477704449713503351563162324245919117014462602419891465171354034371608714253903408954200810304245147721864128089878664917922920522879676248503907337246625683772453784276734000332785920622528007821122617098232933445398850932671123586 (-1119412810756693890573/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_8 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 1808652890709495296259398488090923251159377490169171132737453232687197533216034875881764482357053546523015057609271515925550557041728210531830439477042833715708401916929896116838134236298821038265162245658033203481311414544317895578909251648446594 (-550727045830471371/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_9 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 2315189440605017117850913795531017382358901854554922848572048691762069983199150110689946813058059000651999414034081314259835428976578106742796696332434287243236376319120867445315556104373013910498500382078854288745686553430120099014485306296946818 (-2217771094878433197/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_10 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 2059798262609119483711654928654666931346304789227047266485447305199953779289975290162067971614845641160893103391725033723095309409624822243238898403476488485199669115302568954519857164692914776820199434294158894485533596907251232353155416350982274 (-549011087380148798181/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_11 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 2639426643414625067723254857665662095238321339002055123789763790478325574765278988627097468242870203603473154926911086926131017137040327431734771967979721129155011128317019416924595104409350072176535682368487479376863621932275599001906001251946626 (-551716827666591096003/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_12 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 354225921219849377040194613675970429666276014073503912557540381931331617922563480526025173704466238349643027335123497278498166421323860557912684690355930232950671659482885464093536850180250546118225829035813394034802970136967251254862556973031557 (-225390039644062678017/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_13 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 407592463090805165573865943674857167407869854855184041982092604653768211737192552116065278790907828278463674048297996301875616472013840713049051051440071553595129792263881549712757800646422502026219682014507412557524387336846668469524372129136773 (-1125798290889063801261/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_14 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 1406876551832486979192408372629031596877374206631585179285939099926865855475244947555430698505492259439591647932283771110107242633521325531830269399340333420316977543411603294833445731404081956556852901144783249373539544054027848644159800343970048 (-281228986000819578999/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_15 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 2217042363134968499294607905272415673488077423031017901384380852736456098256960024542985064222602692631545593938928886860449075075780200605401924784810711452741519171673458898264814648344558438939561394934682945216363052992725729666696811742818434 (-2230073920795616739/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_16 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 788805140348507515574183297954451389921270288684738435228190574145389742464667931975915469874264705712856303924773022964179292092087842454797054426764456073344214409353510258192602410280356616495575606760859195301758992237163156365876255626567808 (-2262744132198227888001/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_17 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 1183895622644640825233934937291733087959328528878013236894092214032770184045092661524135672889052683783211730092929761802624524831273289493690088647449674431929218047800854076549020678009643029227346129393993449734525928388597384527811694112207365 (-1130017525422478143453/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_18 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 520137007927215798094298861225289810206372164599552199980868348998514781815627658625866542949457923262164315518893501869204109339082556003455084881981715234581869612609800094803895197356583688028598265732046403655625418073024582474915804838412544 (-7063746635487906207/1562500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_19 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 726118954336484006733892004795462037994754297510805658349065360806747347529071493223536311637948223620689854874813210823604871874228768432017362275827987544677979961831334220452615249945328859947560122283683271398696523498985415384140930106786050 (-1124792184729214808181/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_20 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 901337990112730014450895525269345499869544592942143851190626766371275117081498719292673404130304995791611594902933187115807049984456179471675365762278014502273435700557381232811292005352747175283988446091024364007168759731902374924572453008105734 (-1131693640264261382331/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_21 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 1813477980559625280016431684030991798824203829465294577819287712714125933458390489155754466852909561585851660423406867394067835505545923045045224453035675207133115880004321659455915612196380890753542087225685993943737751917300346242539823575384194 (-1121705867682984980769/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_22 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 445885932289304354793157638393330904851228986449712563031019275435792424045300638439135113669888198060050124933813809726444640674010526473865764655404470411896850511860937137472318053015872120476357187458570230124706530141998376032184410932912258 (-1130062754014603433817/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_3_23 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 721831342915347997754054338532277977739495036865268625974904114156986112379763467004490321429861755884228954484434727746882744010512048544572321277685051092059388105774404182404646400056561484971057740246212948979613872851967852337321528450502918 (-1121561617000152006573/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p13_3 : ChartTree 102 8 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_0)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_1))
          (.split 2 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_2)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_3)))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_4)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_5))
          (.split 1 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_6)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_7))))
      (.split 2 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_8)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_9))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_10)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_11))))
    (.split 1 false
      (.split 2 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_12)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_13))
      (.split 2 false
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_14)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_15))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_16))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_17))
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_18)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_19))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_20))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_21)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_22))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p13_3_23)))))

private theorem support_Hlawka330_advB3Span2Cap64p13_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p13_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_0.Valid model_Hlawka330_advB3Span2Cap64p13_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p13_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_1_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_1.Valid model_Hlawka330_advB3Span2Cap64p13_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p13_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_2_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_2.Valid model_Hlawka330_advB3Span2Cap64p13_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p13_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_3_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_3.Valid model_Hlawka330_advB3Span2Cap64p13_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p13_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_4_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_4.Valid model_Hlawka330_advB3Span2Cap64p13_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p13_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_5_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_5.Valid model_Hlawka330_advB3Span2Cap64p13_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p13_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_6_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_6.Valid model_Hlawka330_advB3Span2Cap64p13_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p13_3_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_7_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_7.Valid model_Hlawka330_advB3Span2Cap64p13_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p13_3_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_8_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_8.Valid model_Hlawka330_advB3Span2Cap64p13_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p13_3_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_9_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_9.Valid model_Hlawka330_advB3Span2Cap64p13_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p13_3_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_10_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_10.Valid model_Hlawka330_advB3Span2Cap64p13_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p13_3_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_11_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_11.Valid model_Hlawka330_advB3Span2Cap64p13_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p13_3_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_12_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_12.Valid model_Hlawka330_advB3Span2Cap64p13_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p13_3_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_13_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_13.Valid model_Hlawka330_advB3Span2Cap64p13_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p13_3_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_14_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_14.Valid model_Hlawka330_advB3Span2Cap64p13_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p13_3_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_15_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_15.Valid model_Hlawka330_advB3Span2Cap64p13_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p13_3_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_16_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_16.Valid model_Hlawka330_advB3Span2Cap64p13_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p13_3_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_17_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_17.Valid model_Hlawka330_advB3Span2Cap64p13_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p13_3_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_18_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_18.Valid model_Hlawka330_advB3Span2Cap64p13_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p13_3_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_19_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_19.Valid model_Hlawka330_advB3Span2Cap64p13_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p13_3_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_20_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_20.Valid model_Hlawka330_advB3Span2Cap64p13_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p13_3_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_21_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_21.Valid model_Hlawka330_advB3Span2Cap64p13_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p13_3_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_22_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_22.Valid model_Hlawka330_advB3Span2Cap64p13_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p13_3_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_3_23_valid : leaf_Hlawka330_advB3Span2Cap64p13_3_23.Valid model_Hlawka330_advB3Span2Cap64p13_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p13_3_23 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p13_3 : tree_Hlawka330_advB3Span2Cap64p13_3.Valid model_Hlawka330_advB3Span2Cap64p13_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p13_3_0_valid,leaf_Hlawka330_advB3Span2Cap64p13_3_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p13_3_2_valid,leaf_Hlawka330_advB3Span2Cap64p13_3_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p13_3_4_valid,leaf_Hlawka330_advB3Span2Cap64p13_3_5_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p13_3_6_valid,leaf_Hlawka330_advB3Span2Cap64p13_3_7_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p13_3_8_valid,leaf_Hlawka330_advB3Span2Cap64p13_3_9_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p13_3_10_valid,leaf_Hlawka330_advB3Span2Cap64p13_3_11_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p13_3_12_valid,leaf_Hlawka330_advB3Span2Cap64p13_3_13_valid⟩,⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p13_3_14_valid,leaf_Hlawka330_advB3Span2Cap64p13_3_15_valid⟩,leaf_Hlawka330_advB3Span2Cap64p13_3_16_valid⟩,leaf_Hlawka330_advB3Span2Cap64p13_3_17_valid⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p13_3_18_valid,leaf_Hlawka330_advB3Span2Cap64p13_3_19_valid⟩,leaf_Hlawka330_advB3Span2Cap64p13_3_20_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p13_3_21_valid,leaf_Hlawka330_advB3Span2Cap64p13_3_22_valid⟩,leaf_Hlawka330_advB3Span2Cap64p13_3_23_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p13_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p13_3.orders model_Hlawka330_advB3Span2Cap64p13_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p13_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p13_3.orders model_Hlawka330_advB3Span2Cap64p13_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p13_3.orders model_Hlawka330_advB3Span2Cap64p13_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p13_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p13_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p13_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p13_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p13_3.signs i (model_Hlawka330_advB3Span2Cap64p13_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p13_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p13_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p13_3 valid_Hlawka330_advB3Span2Cap64p13_3
private def cap_Hlawka330_advB3Span2Cap64p13_4_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p13_4_2_valid : cap_Hlawka330_advB3Span2Cap64p13_4_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p13_4_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p13_4 : ChartReplay 64 17 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 54333593902443593282625177518323719192310450592727769632323537000392509247823279233161281204728809310584966325448219185955874408371509874279890363614868502284917366145257520586160539913299830717775393514883622328107245400296957448103895490647296427534909630839153467055551908545650244300596418626601592417364159596523434778365467688280117188666525935281376741756554996172173110857068651401384065296988966244528298783097160207437577225822949 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p13_0_5,cap_Hlawka330_advB3Span2Cap64p13_0_0,cap_Hlawka330_advB3Span2Cap64p13_4_2,cap_Hlawka330_advB3Span2Cap64p13_0_2,cap_Hlawka330_advB3Span2Cap64p13_0_7,cap_Hlawka330_advB3Span2Cap64p13_0_3,cap_Hlawka330_advB3Span2Cap64p13_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p13_4_0 : ReplayLeaf 17 7 := (decodeReplayLeaf 16 742258544661162913836400011791987113254313683078379223348200338342752152013420954876184982691840773041502518399038058953833680635787994875670138387148138268029233352423086705696905035968149062226435502851564024486981126259310108988642907292086528 (-447833627454767655459/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_4_1 : ReplayLeaf 17 7 := (decodeReplayLeaf 16 468575049556021512690250622191989642782708764456975105425527641017150057388514443033466441761587773934142676092205565115974726922627831072909568852650724731622509558124819919994266608547939408420407993500257007012737997350719022179106380325732608 (-435684011007681703671/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_4_2 : ReplayLeaf 17 7 := (decodeReplayLeaf 16 1613491204251868700118715318882140138236423997368648879662379263851646942135378708818068404560619958556859127596984158347534716936368805769923727766050412826280141517234288325738372725689033603045760079918490862594188680905689674794636754583200004 (-1113511509968231337903/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_4_3 : ReplayLeaf 17 7 := (decodeReplayLeaf 16 714743425901716747796800714531528903150635550110810686240523404110841497679119115033086121510591428799021455520235854400368304274159283687716304152310997516132274898518184255066954932514794412886786127363134053912027046315358808137032869149999621 (-880955682118717863/200000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p13_4_4 : ReplayLeaf 17 7 := (decodeReplayLeaf 16 701446441386093228331690239554627352969842180291399850594114964315497589418381194082023412476882454816610072642929627610126101387621027800784171274120245437439285366337268847894443832312500249214366928413754401173338551902408681135832071895224838 (-1124334094262933776569/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p13_4 : ChartTree 17 7 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p13_4_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p13_4_1))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p13_4_2))
    (.split 1 true
      (.leaf leaf_Hlawka330_advB3Span2Cap64p13_4_3)
      (.leaf leaf_Hlawka330_advB3Span2Cap64p13_4_4))

private theorem support_Hlawka330_advB3Span2Cap64p13_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p13_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p13_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p13_4_0.Valid model_Hlawka330_advB3Span2Cap64p13_4 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p13_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_4_1_valid : leaf_Hlawka330_advB3Span2Cap64p13_4_1.Valid model_Hlawka330_advB3Span2Cap64p13_4 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p13_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_4_2_valid : leaf_Hlawka330_advB3Span2Cap64p13_4_2.Valid model_Hlawka330_advB3Span2Cap64p13_4 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p13_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_4_3_valid : leaf_Hlawka330_advB3Span2Cap64p13_4_3.Valid model_Hlawka330_advB3Span2Cap64p13_4 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p13_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p13_4_4_valid : leaf_Hlawka330_advB3Span2Cap64p13_4_4.Valid model_Hlawka330_advB3Span2Cap64p13_4 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p13_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p13_4_4 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p13_4 : tree_Hlawka330_advB3Span2Cap64p13_4.Valid model_Hlawka330_advB3Span2Cap64p13_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p13_4_0_valid,leaf_Hlawka330_advB3Span2Cap64p13_4_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p13_4_2_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p13_4_3_valid,leaf_Hlawka330_advB3Span2Cap64p13_4_4_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p13_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p13_4.orders model_Hlawka330_advB3Span2Cap64p13_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p13_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p13_4.orders model_Hlawka330_advB3Span2Cap64p13_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p13_4.orders model_Hlawka330_advB3Span2Cap64p13_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p13_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_4_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p13_0_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p13_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p13_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p13_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p13_4.signs i (model_Hlawka330_advB3Span2Cap64p13_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p13_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p13_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p13_4 valid_Hlawka330_advB3Span2Cap64p13_4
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
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p13_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p13_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p13_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p13_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p13_4 p ha hb X h

#print axioms solution
