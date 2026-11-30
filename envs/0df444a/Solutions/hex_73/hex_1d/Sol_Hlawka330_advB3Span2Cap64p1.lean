-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:21:36.834135+00:00
-- url     : https://prove2.me/submissions/cf84cd9f-5755-4dda-94c6-3ba29c2d4a60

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
private def cap_Hlawka330_advB3Span2Cap64p1_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p1_0_0_valid : cap_Hlawka330_advB3Span2Cap64p1_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p1_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p1_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p1_0_1_valid : cap_Hlawka330_advB3Span2Cap64p1_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p1_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p1_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p1_0_2_valid : cap_Hlawka330_advB3Span2Cap64p1_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p1_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p1_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p1_0_3_valid : cap_Hlawka330_advB3Span2Cap64p1_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p1_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p1_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p1_0_4_valid : cap_Hlawka330_advB3Span2Cap64p1_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p1_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p1_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p1_0_5_valid : cap_Hlawka330_advB3Span2Cap64p1_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p1_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p1_0 : ChartReplay 64 50 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 12106041000652044665083412104623641102119610127626985892810991149792061560774865751504580270411010061396851124248576394940707418881030166771180264526123794783325900103738502158735380162617582874494067453181998390091247658978450960767685234458852379600218509581923000225356853925609623080290251309684325978041873167591350494513093576590676876109241171087904623469607248293078767851876579735251790554619075815457040442687758005477278728599574215949335894312680030601422699647799630259578189121209839091271834748244913222636898903162376753828656958752710533549998729983037384400424011805269370483647515498145726620563287911024120763031497394760925846966653716063705139518018001594002524148954792049060599537385611568803191010079400477940975897448553145549486872521888116853697368580377377423531327629139509206695036027033248034871797404903172755384503169116943831959186756998838604492732404624415054135026491115284022036301241872983109476968252710755772796230459829458046936462556782175384824883889715239109613027462344154965105676628167715917040387264581255094710818787477842963152859559259443029628193490443974856976119667122222959114396071133835031175370960241318583007019887733466457300338868614818413936014856234596344229024925487242324793266240734557544718164480662254918668769999233483543063 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p1_0_0,cap_Hlawka330_advB3Span2Cap64p1_0_1,cap_Hlawka330_advB3Span2Cap64p1_0_2,cap_Hlawka330_advB3Span2Cap64p1_0_3,cap_Hlawka330_advB3Span2Cap64p1_0_4,cap_Hlawka330_advB3Span2Cap64p1_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p1_0_0 : ReplayLeaf 50 6 := (decodeReplayLeaf 12 7000722217716248701246841896153681924589008273482905646380629267684820422278243317695166742836658894631769311854511478875788643738502438499414277394769560832763963445330244993324908800 (-1099139871155910094497/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_0_1 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 1635975358215569418087002685500058872001759451268851483516649840813873345347276472771609974550585345659457396033901570161449851458046974314140431500818505992592105641417532083013899338257620092357835184613449246045292358610251733999508670137729280 (-1084225483361117147439/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_0_2 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 293844862587886654206937457809395813042492964618563906819636984410444224750161990342787075421032522383546338665509200280137161287458797287701020454629275288345830711421597450084741583653437203215164436184107954904838814170733979318725091978309761 (-560668285642127302713/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_0_3 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 298634867221449712477412893792016415320359979400395208323588398010692473362474428266770240130184847493421373043947259293318542367960443443464324583370138602178814322581075528524945282791040465416401719443588645229371840910701525329790701730803971 (-2235124780991365984209/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_0_4 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 170437575254755085202417806410492969347810242186855154352483755375225466792505567638168821118144949269375980353091231732597188225606626250152412734148303993030191758266022518172614743792564653381275969678049885260757446665986565905458116971298945 (-2181911661129428027307/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_0_5 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 2765500459300692764358058767373249177397396917133563620356837787683805172715506263391705275095474995968398465634954647071713936355595042564260754640589630438820847613163904881754789588903824422322190636915744013882710781931692474678384398420640004 (-1119427545896448475521/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_0_6 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 1096190916245795747376803953272838194648254104941689195680807726592257262383149750051589468574284458982143965985678170627929972383757480267576124997293461269800180470576665274288764811149753995179854758388615496283663548834733378357315792077029636 (-22106527568919602847/5000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_0_7 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 303790101926800914806413029651360386522166780746265873900543184527836662802931584901417017385293523396487100836554544700624411357109209498634085281241392883806002056275492969082292513270223878213796751761215545552494762998863949351980633514049792 (-2235330685553352928209/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_0_8 : ReplayLeaf 50 6 := (decodeReplayLeaf 12 1762257540105282975634928323265128281571595441304952694988570283736159750419698775791525388399297867629073625555699003926963099444083304710273943993630262698938998568232956116200280193 (-274433284875318669291/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_0_9 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 2921009209070384737346962913837476231293797659811795736511985719343441572222317560115585589788621114424193451802397427644932906689768394097891183782633222611674715095433863727224544287932611520206922464488277314247486342593692244539107098692075776 (-1119222575335524030177/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_0_10 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 1399679029331614793619420460034134724317882066957937906567718749171747693172537972870938179462120268746443376383913054879355955809653593271978292271429824666681323567093992702115307153081036083520252571275866399853872740235517641090275030653174019 (-44592805668772736649/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_0_11 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 173456075991408015855108861322533162272623047626599476438477211824321866070174553009761728351610523199726099625770690654237329939669619417482852466766031479164118866814861591840176955230172614497711098508572919829638497742276798897762323238666370 (-1127292828053855424999/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_0_12 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 1281486493942034823886977883034180225612121531347794746124862930221676920187539133179616207586180748946306095931227418110969889726818813509706211873964598535537327203246162795827025877589269588978047758593500814164704704410555136410715435549294852 (-13951963244769204183/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_0_13 : ReplayLeaf 50 6 := (decodeReplayLeaf 12 3062147174762902192953669408969346855333810260928177827194801532917428024430280015578471025189192515059777467262981593441272048548859071612055699998659122545298674492989751462131106052 (-560110866738177832017/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p1_0 : ChartTree 50 6 :=
  .split 1 false
    (.split 0 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_0_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_0_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_0_2))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_0_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_0_4))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_0_5)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_0_6))))
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_0_7)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_0_8))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_0_9)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_0_10)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_0_11)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_0_12)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_0_13))))

private theorem support_Hlawka330_advB3Span2Cap64p1_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p1_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p1_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p1_0_0.Valid model_Hlawka330_advB3Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p1_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p1_0_1.Valid model_Hlawka330_advB3Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p1_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p1_0_2.Valid model_Hlawka330_advB3Span2Cap64p1_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p1_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p1_0_3.Valid model_Hlawka330_advB3Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p1_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p1_0_4.Valid model_Hlawka330_advB3Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p1_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p1_0_5.Valid model_Hlawka330_advB3Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p1_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p1_0_6.Valid model_Hlawka330_advB3Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p1_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p1_0_7.Valid model_Hlawka330_advB3Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p1_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p1_0_8.Valid model_Hlawka330_advB3Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p1_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p1_0_9.Valid model_Hlawka330_advB3Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p1_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p1_0_10.Valid model_Hlawka330_advB3Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p1_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p1_0_11.Valid model_Hlawka330_advB3Span2Cap64p1_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p1_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p1_0_12.Valid model_Hlawka330_advB3Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p1_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p1_0_13.Valid model_Hlawka330_advB3Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p1_0_13 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p1_0 : tree_Hlawka330_advB3Span2Cap64p1_0.Valid model_Hlawka330_advB3Span2Cap64p1_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p1_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p1_0_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p1_0_2_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p1_0_3_valid,leaf_Hlawka330_advB3Span2Cap64p1_0_4_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p1_0_5_valid,leaf_Hlawka330_advB3Span2Cap64p1_0_6_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p1_0_7_valid,leaf_Hlawka330_advB3Span2Cap64p1_0_8_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p1_0_9_valid,leaf_Hlawka330_advB3Span2Cap64p1_0_10_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p1_0_11_valid,⟨leaf_Hlawka330_advB3Span2Cap64p1_0_12_valid,leaf_Hlawka330_advB3Span2Cap64p1_0_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p1_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p1_0.orders model_Hlawka330_advB3Span2Cap64p1_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p1_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p1_0.orders model_Hlawka330_advB3Span2Cap64p1_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p1_0.orders model_Hlawka330_advB3Span2Cap64p1_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p1_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p1_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p1_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p1_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p1_0.signs i (model_Hlawka330_advB3Span2Cap64p1_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p1_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p1_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p1_0 valid_Hlawka330_advB3Span2Cap64p1_0
private def cap_Hlawka330_advB3Span2Cap64p1_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p1_1_5_valid : cap_Hlawka330_advB3Span2Cap64p1_1_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p1_1_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p1_1 : ChartReplay 64 51 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1004319647926367530748068356099116582173325267029047613043136155074677277356173760980196542909033233990126079940380914292736102046965728935995274962518141882753222988590353345259126812730334960395968155866515515742204405744197001419700156672050948122220294192369245644287721186855675834512438267484777522484212253225851108236573503783135761280522106094670749700242737413016915533587076513050850581954429918617515318403450340238130263271653587773375672639528441802348743199611738434744974966490315113675511434780013075279559308927816851219183510478089552267411689652878990214846938253223419105546565268202082547019363005863560320801622199711939693956465740165234040782894737866959042177955234218635017356640991759070244071718437060331179537124575645909068429996658358637947462273155127000507049025378843341642752767616603938064268604987211024383257145835931627491425610443191183464875876406920221463529245818399331916337923268320145933132860981016019599837634331894615565469419942750195461112364252174349662809523852244420266570073240142304719238769002178971157756770667970199584794983951127680046216343713761203936146484515801996106153068020601968882585559870918686955419433299598285574617367671694873295339525109392347167174119826876582065023192470262072273544524160249768027303856970898558550424111738220765146934827431 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p1_0_0,cap_Hlawka330_advB3Span2Cap64p1_0_1,cap_Hlawka330_advB3Span2Cap64p1_0_2,cap_Hlawka330_advB3Span2Cap64p1_0_3,cap_Hlawka330_advB3Span2Cap64p1_0_4,cap_Hlawka330_advB3Span2Cap64p1_1_5,cap_Hlawka330_advB3Span2Cap64p1_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p1_1_0 : ReplayLeaf 51 7 := (decodeReplayLeaf 12 8099296903788950202879865955892535188053569713513753382225238568211989369787208088855837310454380489839741211874531163506674689028965096570229965802004469756939157774402452626613436672 (-219128063404364270271/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_1_1 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 1200233508257903291513657898026312856726901650699318709002797311694622179381592078789338861478442650271233551364716740345649970476568040076123896013315733280422927583437559696636063063686439783238686653115575463195500215740430881088033301552160897 (-216944219091653027787/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_1_2 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 577151188115339216930303823638438190567636076370191611512623241413242186080766817908303725503513789287220833611239424053940107633451502588884899329076606968150608386065149459514991539999734563747097250955063148729555698879210944210365843063668994 (-140134698993769098837/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_1_3 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 805356480564415325679854202374677518676893984263547669823694972360005238596522762642057082997364921639336946503911195863310529033060565940693529656159670834333538795177297281388454078996749037519967001832461207912231223962092701091044911140692224 (-223704583423894488879/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_1_4 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 4625180370380325511201071253160995336602999922503827661831532047813646807917230043004225191945743651479784191756999698826430084402412053761615965280427966738915696651068730925634146990160857197104632627363670612457245844539371541916158615003265 (-1089805563297382509807/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_1_5 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 2511256466303495239961811154765578123227239487838393038680096815898804496994625669967386077881222033781620382657752785391575905919054624212783645555658443400504639793462693425357042892554832116478036268096803828268015485679170809840402049894482176 (-223743834058438701999/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_1_6 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 1198750369938283223678477457684734193415303486989718746834902248761385698769071422934482648730377432010318981711563530195023196908405109520901756747832313783300457401651954379128089242691850590112414012397251605724671241110281871285415131636142210 (-69095579826899509467/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_1_7 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 818169721470478427753834099441056795579849530965876608298445485045261506945342247939430014822979591058978045117893496834609663227148373685525853480303961486724553827881459987466378562876594659037884775049005283307194865768356789269133182821634307 (-223688365074206693667/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_1_8 : ReplayLeaf 51 7 := (decodeReplayLeaf 12 1516467187905982463617557697315214303092288764893282006558238205742069340510582055134631258141146730857988076412481318666526195485883313981892508597723380877114561294566434669041721473 (-218966695076489240493/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_1_9 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 2974709776789337292433241481717552191953070842197383369428972701864577370405301097088624044977825216508902569114954089197979471704368393757098294320796894644117880890398348409377678487426016581135877309489923337889802380815266463086652374559719684 (-559512517089084625431/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_1_10 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 1181256834073622861629460258655107506169025267328616225680122705402280491823605515664513840569082125673569909125993189924213705955297424475199299101578890401417402820751748420252198924888573694661422064289403899496089377671297784378201955900555524 (-556847560382513552481/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_1_11 : ReplayLeaf 51 7 := (decodeReplayLeaf 15 605305665006336852793169045041364493586083501809627601114104306321691522310418334242758362479084227430535934105200629685873368659132143355997119534936828094486528008617491354010687708137592389448745632009457317433872430920762302726 (-281816891115172667169/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_1_12 : ReplayLeaf 51 7 := (decodeReplayLeaf 16 1462651653448006805309761646748020277534421169725493763942940946378652927922131078358446450196203799958591135405333215159927245774640421663814302550426736170481549656195721961675166388254949977408648213380343283246597807365562385346132879069905155 (-44642895906642105639/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_1_13 : ReplayLeaf 51 7 := (decodeReplayLeaf 12 5051319744329282301529963247367110275066427200188825463919809207007678562185646798134239671615291558556599005227545167735097428992960962490964177447997739009496807220696351698425184516 (-35046095680546889013/7812500000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p1_1 : ChartTree 51 7 :=
  .split 0 false
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_1_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_1_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_1_2))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_1_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_1_4))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_1_5)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_1_6))))
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_1_7)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_1_8))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_1_9)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_1_10)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_1_11)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_1_12)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_1_13))))

private theorem support_Hlawka330_advB3Span2Cap64p1_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p1_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p1_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p1_1_0.Valid model_Hlawka330_advB3Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p1_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p1_1_1.Valid model_Hlawka330_advB3Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p1_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p1_1_2.Valid model_Hlawka330_advB3Span2Cap64p1_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p1_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p1_1_3.Valid model_Hlawka330_advB3Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p1_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p1_1_4.Valid model_Hlawka330_advB3Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p1_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p1_1_5.Valid model_Hlawka330_advB3Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p1_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p1_1_6.Valid model_Hlawka330_advB3Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p1_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p1_1_7.Valid model_Hlawka330_advB3Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p1_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_1_8_valid : leaf_Hlawka330_advB3Span2Cap64p1_1_8.Valid model_Hlawka330_advB3Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p1_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_1_9_valid : leaf_Hlawka330_advB3Span2Cap64p1_1_9.Valid model_Hlawka330_advB3Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p1_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_1_10_valid : leaf_Hlawka330_advB3Span2Cap64p1_1_10.Valid model_Hlawka330_advB3Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p1_1_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_1_11_valid : leaf_Hlawka330_advB3Span2Cap64p1_1_11.Valid model_Hlawka330_advB3Span2Cap64p1_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p1_1_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_1_12_valid : leaf_Hlawka330_advB3Span2Cap64p1_1_12.Valid model_Hlawka330_advB3Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p1_1_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_1_13_valid : leaf_Hlawka330_advB3Span2Cap64p1_1_13.Valid model_Hlawka330_advB3Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p1_1_13 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p1_1 : tree_Hlawka330_advB3Span2Cap64p1_1.Valid model_Hlawka330_advB3Span2Cap64p1_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p1_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p1_1_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p1_1_2_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p1_1_3_valid,leaf_Hlawka330_advB3Span2Cap64p1_1_4_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p1_1_5_valid,leaf_Hlawka330_advB3Span2Cap64p1_1_6_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p1_1_7_valid,leaf_Hlawka330_advB3Span2Cap64p1_1_8_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p1_1_9_valid,leaf_Hlawka330_advB3Span2Cap64p1_1_10_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p1_1_11_valid,⟨leaf_Hlawka330_advB3Span2Cap64p1_1_12_valid,leaf_Hlawka330_advB3Span2Cap64p1_1_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p1_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p1_1.orders model_Hlawka330_advB3Span2Cap64p1_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p1_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p1_1.orders model_Hlawka330_advB3Span2Cap64p1_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p1_1.orders model_Hlawka330_advB3Span2Cap64p1_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p1_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_1_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p1_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p1_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p1_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p1_1.signs i (model_Hlawka330_advB3Span2Cap64p1_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p1_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p1_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p1_1 valid_Hlawka330_advB3Span2Cap64p1_1
private def cap_Hlawka330_advB3Span2Cap64p1_2_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p1_2_4_valid : cap_Hlawka330_advB3Span2Cap64p1_2_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p1_2_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p1_2_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p1_2_5_valid : cap_Hlawka330_advB3Span2Cap64p1_2_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p1_2_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p1_2 : ChartReplay 64 75 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2134646331244883037636593998476332276368418467278148542392398191185437198959986293773954048054569614123813343155502993107465281637470575200006871822643117188481712065826757924284710321156087172408075067747489708360211381733932356688093295770654846683056318032462312293944261564410492446659381303789115494936891758359100309485223060377315990985064065374456875603707428957362043397323776834245876354593135893334491881491362365459670945863230263955713863731652745611283944660153454642420095625217173374474338782605692602694513703844524425640630666842640461840563475923739192908221715611917699825017692861361211979053725244811492453058101440806369287425991934653020639929118684942379609793612652438920055587110424940566433521915399673770978189720380113875276026044473294117684759607252843535598765243051974411966146625785487622942449931810146695339593375489033843594276425775322127670467770455379288924381001510255459899245395498196718443090430563408841591346972562842623185189682478413085389698789773470844169399747655969616901515992364826246429355555460397809986086254901146345172226132241912237339927030601741000888092356753628152497735275674782290782878355221344188478939523149480545043554409885142338992798123142825704410726220161581586598344215809515490010467357623321953139503368149767172686027274547465070498029669771346507107917176751874165982002759439458711898618452499996090288160920059016572466929025165049758017543377854343158356574557042199791828351005332636395828231528673494292510246838469028264149338963866253229327687225073330260201243388475560498163178963990000739510509842475146592228769239376268924312614872313202449939805800537086130900324323369571403542360313393214094363800102197514752255614066745769848980354416805654296887646215976750206381728786780708184034102016481920665506924760666768964594016381597316127986206543175693440657474867750325666254735841591359690014647551263121238330415460301860390683259938748130702450 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p1_0_0,cap_Hlawka330_advB3Span2Cap64p1_0_1,cap_Hlawka330_advB3Span2Cap64p1_0_3,cap_Hlawka330_advB3Span2Cap64p1_0_4,cap_Hlawka330_advB3Span2Cap64p1_2_4,cap_Hlawka330_advB3Span2Cap64p1_2_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p1_2_0 : ReplayLeaf 75 6 := (decodeReplayLeaf 12 5695064062761841860489363464886763866583887176206004119420034721090262930692969380812131283190120223824653637525641245148950913015729884672220364144958722149051282295530439163715223808 (-1103331067738175583693/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_1 : ReplayLeaf 75 6 := (decodeReplayLeaf 16 407460379101785079327797821178517544636280205277473961295841920022774857628681889616113996374589617351665115755602731050773128602000257546537458817920045107295407809229167308642855581188630264616840298049479519408462025133355000518298838078836992 (-2176702269960635671497/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_2 : ReplayLeaf 75 6 := (decodeReplayLeaf 16 761541061913687419002560085847330084398129973821236659367732175633845706886996052451163051614202124523254680272195572690359942190008107709735991534649698996360406502623234119950116318776589865276953598996690791068318187911730121367617404995035394 (-279647564497306240149/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_3 : ReplayLeaf 75 6 := (decodeReplayLeaf 16 445295526495748803427951907607243953928172499957453776107371170589634692902133180613176278648408247158309100635551052793573060786383324206244762327237198798519809020871247730357638054118805825257925468700733385616569712577132158903364569445400834 (-541097525084010476127/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_4 : ReplayLeaf 75 6 := (decodeReplayLeaf 16 800429677447252435593763834139706033466455832087255723951363437335768850408128543298920924801285303404872117416654403266971144566467226864488421112564217039775007198414961082393490616014475391767529752105334481999304541177717571325124699640844544 (-279727234122865036431/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_5 : ReplayLeaf 75 6 := (decodeReplayLeaf 11 497105402574142253137165013474265359690662940934727996128748315049110817541038138673458950103767982973762280810108901378089800441899994217047926404258403622293548794114 (-13619614272700228539/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_6 : ReplayLeaf 75 6 := (decodeReplayLeaf 16 3280174435215877493902571976792122788277389252070347207941397522487695021535117811726480278472511736669874369671024683578410317372007457847264089298612960167127732142817922339404212285866323568505086067915905332334742852328018254672140010370175232 (-2244505793926676763963/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_7 : ReplayLeaf 75 6 := (decodeReplayLeaf 16 2782599983234391457104012213086115452634671683537327960821265126247779580460294052930618137607024144494694226034004573551588725168813163185678493658440261095897114717382685889152737709418421207588910080649764951961836348491924542396276433424683264 (-2228173229879787466431/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_8 : ReplayLeaf 75 6 := (decodeReplayLeaf 16 2099302523412745500197150524188375036883208799262902322193988685752445061379139242479856223316101370340897102394051557897664139090683358317530021356955012474315554565494008253793387954680011835951485996194655583200587906862469966669026866443710720 (-2233995096407976067533/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_9 : ReplayLeaf 75 6 := (decodeReplayLeaf 16 1403676712359577629128973690099946646629100437301019352005845604706394083572561515399684466808517586307420943627687486592730521535478870030167976156162240577593774359661258063265163835826835605167636261699478427373413760279406004102328042658566400 (-448511360461021712937/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_10 : ReplayLeaf 75 6 := (decodeReplayLeaf 16 1418990328443313686485875297538630423494313100544133502604805485453201061545995303084728568217488441078663648003851744537375356723819933134060445149753581746699664143784331852111594358076715826819779316381356917689067345220815835513622258944803074 (-224150472395038520709/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_11 : ReplayLeaf 75 6 := (decodeReplayLeaf 16 1234253874176044150018092445665334322837032409042490996986721199058581801507669613109176618866571640642645620262099454442796779463610098442730204807756661624279975701452034028820828915209213218267292779076879988549538925716970710723293257930944641 (-281727684529650922161/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_12 : ReplayLeaf 75 6 := (decodeReplayLeaf 16 3156276267413987820026784327076475145686389648432489526666418320559944788610231891153518567726606415477038464610369121716207974939534886592820966077548985022902594710126025783961396988131814112518891512380704180177297175127723527587628881003118851 (-1122013943384804705031/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_13 : ReplayLeaf 75 6 := (decodeReplayLeaf 16 2238249826757154651275217683642808569806925250978725717156739336498358771882702286453728761306108645802934964378410466677539384931495541325638460256855351921692550277348084794442631798733375044018961536379086225356387947777800477831336015270904067 (-2231706175121753862063/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_14 : ReplayLeaf 75 6 := (decodeReplayLeaf 16 2725750575934168112225395541390272585732512898736401965014111210965974144780973274471914007935784993078799477629581113002412350556435489296264964791384210512617042940946821635846046431113962160304632374231195729392924106871428140732895721524785411 (-445849835088756574413/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_15 : ReplayLeaf 75 6 := (decodeReplayLeaf 16 1303107713069167665082738999088567133067038782317744699712867631061582387354557029974024174400331047755400117229920537828856885583263129753053178833466954788255940179276930308886883074215499726740471919106514873701517171694490344355509756891095299 (-1121339316777372818991/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_16 : ReplayLeaf 75 6 := (decodeReplayLeaf 16 1423277913817517948550130943258365043256994015880136839566685688984031060358475752886248606022949673872168423938677542170344332631343827805288208532562746051031867126915854222637801208664481420830150956280502674634846232821330523930652019019186435 (-224079057477378123447/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_17 : ReplayLeaf 75 6 := (decodeReplayLeaf 15 689938586905378526656039515841840869893608713920387005290535029864887432837161488768795484810573055252882230509206522927286702151632453415584811204240115766053776796752364921913468621128082784782241602158105017924979482630400237698 (-224705470727056795671/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_18 : ReplayLeaf 75 6 := (decodeReplayLeaf 16 141375945991646662596999915008326447549306625578623324321430762740715201806805366270544041794451933430641230991150832758472070130528159215965756163382214825292016746171904158125136375574297741735456194294431754074356259807757089114984494926938371 (-1105486845144275231613/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_2_19 : ReplayLeaf 75 6 := (decodeReplayLeaf 12 9593606374870096678625515307713847337262505353027223156341506724867579621290796264738501281460184182102596538517176686229496884958890891453583057816279041789401394094281272791422435587 (-1110355166304943893261/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p1_2 : ChartTree 75 6 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_1))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_3)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_4)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_5))
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_6)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_7))
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_8)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_9)))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_10))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_11)
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_12)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_13))
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_14)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_15)))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_16)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_17)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_18)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p1_2_19))))

private theorem support_Hlawka330_advB3Span2Cap64p1_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p1_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_0.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p1_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_1.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p1_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_2.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p1_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_3.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p1_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_4.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p1_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_5_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_5.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p1_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_6_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_6.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p1_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_7_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_7.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p1_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_8_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_8.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p1_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_9_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_9.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p1_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_10_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_10.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p1_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_11_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_11.Valid model_Hlawka330_advB3Span2Cap64p1_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p1_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_12_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_12.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p1_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_13_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_13.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p1_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_14_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_14.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p1_2_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_15_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_15.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p1_2_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_16_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_16.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p1_2_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_17_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_17.Valid model_Hlawka330_advB3Span2Cap64p1_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p1_2_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_18_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_18.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p1_2_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_2_19_valid : leaf_Hlawka330_advB3Span2Cap64p1_2_19.Valid model_Hlawka330_advB3Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p1_2_19 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p1_2 : tree_Hlawka330_advB3Span2Cap64p1_2.Valid model_Hlawka330_advB3Span2Cap64p1_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p1_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p1_2_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p1_2_2_valid,leaf_Hlawka330_advB3Span2Cap64p1_2_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p1_2_4_valid,leaf_Hlawka330_advB3Span2Cap64p1_2_5_valid⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p1_2_6_valid,leaf_Hlawka330_advB3Span2Cap64p1_2_7_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p1_2_8_valid,leaf_Hlawka330_advB3Span2Cap64p1_2_9_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p1_2_10_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p1_2_11_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p1_2_12_valid,leaf_Hlawka330_advB3Span2Cap64p1_2_13_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p1_2_14_valid,leaf_Hlawka330_advB3Span2Cap64p1_2_15_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p1_2_16_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p1_2_17_valid,⟨leaf_Hlawka330_advB3Span2Cap64p1_2_18_valid,leaf_Hlawka330_advB3Span2Cap64p1_2_19_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p1_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p1_2.orders model_Hlawka330_advB3Span2Cap64p1_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p1_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p1_2.orders model_Hlawka330_advB3Span2Cap64p1_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p1_2.orders model_Hlawka330_advB3Span2Cap64p1_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p1_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_2_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_2_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p1_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p1_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p1_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p1_2.signs i (model_Hlawka330_advB3Span2Cap64p1_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p1_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p1_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p1_2 valid_Hlawka330_advB3Span2Cap64p1_2
private def model_Hlawka330_advB3Span2Cap64p1_3 : ChartReplay 64 28 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 28291724432544044371748006438638527190688410435831542223375574473116238425231177178572873897028496982610997687456450247696856837820333371924621561353049255614511992756358764416585464036858309632169318090197863451337991300780328734156167548692761968160498828390389330119028711227006213520314363823134727532032490967562689795336806516523215398929864902210355316483530244500023502008448407252447671375732209048876409090561000686458507405674634894537494342168776153044296291326248010645015555507095873200298261462620744369691913841798240487323694063206313499983677880845099959902569617026604441879556732088808604207264152606806461210035317881804115051290685001930037835924561207815640691459371709322145571411001844088852212804780 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p1_0_0,cap_Hlawka330_advB3Span2Cap64p1_0_2,cap_Hlawka330_advB3Span2Cap64p1_0_3,cap_Hlawka330_advB3Span2Cap64p1_0_5,cap_Hlawka330_advB3Span2Cap64p1_2_5,cap_Hlawka330_advB3Span2Cap64p1_0_1,cap_Hlawka330_advB3Span2Cap64p1_1_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p1_3_0 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2745441144413667522899429670447901949324361854578630710791044030573629859305913634292686056234087263854113903879118673997199828921279129673994388178600562897922254168823592346639147230432054288272628325492013136263987144180752239915283772815147264 (-1117909256055655611/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_3_1 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2509212902208337300578240560726546384136851322989019243998611723401364682755791857928791180607378311366432876996968605585724042825254048636227850554088197949698503297512248919602687245505404707277896894139372382839216191755139338752852382407450882 (-1101430710964259211/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_3_2 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2685195217261696046440048824860469348292738552079843956571520681347266848316100113154207405262784308191935205847505485388983185169366443596994681636024159614368187677228797078739694401197162504005815112031525971082351982723270710324161536561479936 (-275734877360960109/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_3_3 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2047737126846608760045500041487165694028007092724418907817513932154542986760916664285681664382549932077532803356266195671908337643574377169419931395545684878231505018709268467496038427717674351562468360366532230923626566798423435556881929416847490 (-539831412768903595863/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_3_4 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2731224885548905329053243553981704382064936696080670982492874178582899494043823321530490619414350786479781686065156124324816297072682948994890025163102784323111602935581072648568275245685878719471928045285712887832706388165719475338851852382863620 (-109858379843780439/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_3_5 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2005702328518774115143322412806766434308226553631944689675811395991488662898997962232443311971668821905968834219130852086537791797231114456423696869772517405145168093205716773371288428881850558804469515191512426856487713574629965322008424593981700 (-2130199088260045587093/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_3_6 : ReplayLeaf 28 7 := (decodeReplayLeaf 12 9710138075429031518995073048940468463512235695641971500407769957967916351213532204225585301205776972712152532430658882695509374672667914262606279355367951571641680174521697038089814276 (-1109895147853890311679/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p1_3 : ChartTree 28 7 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_3_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_3_1))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_3_2)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_3_3)))
    (.split 1 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_3_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_3_5))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p1_3_6))

private theorem support_Hlawka330_advB3Span2Cap64p1_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p1_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p1_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p1_3_0.Valid model_Hlawka330_advB3Span2Cap64p1_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p1_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_3_1_valid : leaf_Hlawka330_advB3Span2Cap64p1_3_1.Valid model_Hlawka330_advB3Span2Cap64p1_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p1_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_3_2_valid : leaf_Hlawka330_advB3Span2Cap64p1_3_2.Valid model_Hlawka330_advB3Span2Cap64p1_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p1_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_3_3_valid : leaf_Hlawka330_advB3Span2Cap64p1_3_3.Valid model_Hlawka330_advB3Span2Cap64p1_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p1_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_3_4_valid : leaf_Hlawka330_advB3Span2Cap64p1_3_4.Valid model_Hlawka330_advB3Span2Cap64p1_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p1_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_3_5_valid : leaf_Hlawka330_advB3Span2Cap64p1_3_5.Valid model_Hlawka330_advB3Span2Cap64p1_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p1_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_3_6_valid : leaf_Hlawka330_advB3Span2Cap64p1_3_6.Valid model_Hlawka330_advB3Span2Cap64p1_3 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p1_3_6 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p1_3 : tree_Hlawka330_advB3Span2Cap64p1_3.Valid model_Hlawka330_advB3Span2Cap64p1_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p1_3_0_valid,leaf_Hlawka330_advB3Span2Cap64p1_3_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p1_3_2_valid,leaf_Hlawka330_advB3Span2Cap64p1_3_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p1_3_4_valid,leaf_Hlawka330_advB3Span2Cap64p1_3_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p1_3_6_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p1_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p1_3.orders model_Hlawka330_advB3Span2Cap64p1_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p1_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p1_3.orders model_Hlawka330_advB3Span2Cap64p1_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p1_3.orders model_Hlawka330_advB3Span2Cap64p1_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p1_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_2_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_1_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p1_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p1_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p1_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p1_3.signs i (model_Hlawka330_advB3Span2Cap64p1_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p1_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p1_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p1_3 valid_Hlawka330_advB3Span2Cap64p1_3
private def model_Hlawka330_advB3Span2Cap64p1_4 : ChartReplay 64 25 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 61083025228433523992845096023082413910076581150188271282870662410616810868269770524945969104576271279574215432144412783229365479456944615389643890187260732057081133165055967106437101988121700435275284997189223263236767691104929693736794460083455506037993949577184570514480772163454452686322694961402311292756907813465878660288735108615029317841714460789148426505010460770747873599486740412309394445809477538219860357780715374593458015797255640511817130668608378730109932950675996032517881863277081518326028567142747549140229993338981023068230767861357701224768757190405223455508656057428747634463107331413426541016926504231727515798562523534102137 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p1_0_2,cap_Hlawka330_advB3Span2Cap64p1_0_0,cap_Hlawka330_advB3Span2Cap64p1_0_1,cap_Hlawka330_advB3Span2Cap64p1_0_5,cap_Hlawka330_advB3Span2Cap64p1_1_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p1_4_0 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 2795706356306187468834927795042104762853096121903955464558738035032469042323235987877482905646135612631551093462153854549851774665111904382230312168408602645900454803416500981811460758851758595531383412304670348833058044866606344859869726461448448 (-565174120528383207/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_4_1 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 2517915572685843674691735658901885168657366779950998254689058832478556082448927943349278367995141104300895622258865708478644192233483619609037571199330281115361327195642406896598581470159674516133310129016898986851831275728583504162179843212935424 (-542417713801283943/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_4_2 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 2685208709572150098170754143948464873232205440450550470881403485441405790701097693850060153301853515189604942704579897718377664599472210188672194089988318534926958239737694790331120748289668516616243001621400350818333065483259692165907852177670401 (-2205817003275935127/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_4_3 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 2068322485559751881663768099697006482922036849183291230698478015259468881373042892412827890082972970361906330402969916309431790680888637932080134612349342244774681138298468034574889944725212346526295471208150013157726748073915918292080392663490690 (-2126335354444593393/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_4_4 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 2704604817492416963599831974712792850995786586983480754221916299801560496181253275457768061338363120982247489510346558478330790810344789077983526083863994919228480586403647838285519033043170070150333143472213710827813203081659782044335296501588227 (-551619641276671381947/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_4_5 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 2005702302471842736706391654682345376803312656478168728989254363161771705031423825410326672906147057758215185087463214652736030350687735687333255275373578937726504976985361419177896075274057575488685592624310563635008248124677363349122467455009027 (-2130199078938649466769/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p1_4_6 : ReplayLeaf 25 5 := (decodeReplayLeaf 14 59662263181442244460976661107870565658289160944396353259724725961554503286219739496967502287675057461951416518299910515031787407662676245035112827126719714026304723244395225685734238709835020243437882580526372454659 (-110989514752552313481/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p1_4 : ChartTree 25 5 :=
  .split 0 false
    (.split 1 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_4_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_4_1))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_4_2)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_4_3)))
    (.split 1 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_4_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p1_4_5))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p1_4_6))

private theorem support_Hlawka330_advB3Span2Cap64p1_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p1_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p1_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p1_4_0.Valid model_Hlawka330_advB3Span2Cap64p1_4 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p1_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_4_1_valid : leaf_Hlawka330_advB3Span2Cap64p1_4_1.Valid model_Hlawka330_advB3Span2Cap64p1_4 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p1_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_4_2_valid : leaf_Hlawka330_advB3Span2Cap64p1_4_2.Valid model_Hlawka330_advB3Span2Cap64p1_4 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p1_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_4_3_valid : leaf_Hlawka330_advB3Span2Cap64p1_4_3.Valid model_Hlawka330_advB3Span2Cap64p1_4 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p1_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_4_4_valid : leaf_Hlawka330_advB3Span2Cap64p1_4_4.Valid model_Hlawka330_advB3Span2Cap64p1_4 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p1_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_4_5_valid : leaf_Hlawka330_advB3Span2Cap64p1_4_5.Valid model_Hlawka330_advB3Span2Cap64p1_4 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p1_4_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p1_4_6_valid : leaf_Hlawka330_advB3Span2Cap64p1_4_6.Valid model_Hlawka330_advB3Span2Cap64p1_4 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p1_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p1_4_6 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p1_4 : tree_Hlawka330_advB3Span2Cap64p1_4.Valid model_Hlawka330_advB3Span2Cap64p1_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p1_4_0_valid,leaf_Hlawka330_advB3Span2Cap64p1_4_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p1_4_2_valid,leaf_Hlawka330_advB3Span2Cap64p1_4_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p1_4_4_valid,leaf_Hlawka330_advB3Span2Cap64p1_4_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p1_4_6_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p1_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p1_4.orders model_Hlawka330_advB3Span2Cap64p1_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p1_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p1_4.orders model_Hlawka330_advB3Span2Cap64p1_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p1_4.orders model_Hlawka330_advB3Span2Cap64p1_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p1_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p1_1_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p1_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p1_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p1_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p1_4.signs i (model_Hlawka330_advB3Span2Cap64p1_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p1_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p1_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p1_4 valid_Hlawka330_advB3Span2Cap64p1_4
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
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p1_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p1_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p1_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p1_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p1_4 p ha hb X h

#print axioms solution
