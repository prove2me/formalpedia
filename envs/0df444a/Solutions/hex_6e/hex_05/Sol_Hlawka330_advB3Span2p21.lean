-- Prove2me | solution 1 for Hlawka330.advB3Span2p21
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:43:56.666732+00:00
-- url     : https://prove2.me/submissions/d151b236-0f50-4c87-a910-1df7d3a65e04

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
private def cap_adv330B3Span2p21_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p21_0_0_valid : cap_adv330B3Span2p21_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p21_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p21_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p21_0_1_valid : cap_adv330B3Span2p21_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p21_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p21_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p21_0_2_valid : cap_adv330B3Span2p21_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p21_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p21_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p21_0_3_valid : cap_adv330B3Span2p21_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p21_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p21_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p21_0_4_valid : cap_adv330B3Span2p21_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p21_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p21_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p21_0_5_valid : cap_adv330B3Span2p21_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p21_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p21_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p21_0_6_valid : cap_adv330B3Span2p21_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p21_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B3Span2p21_0 : ChartReplay 64 48 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2051366423677477503169970610952644542815190717949601575942056243220186658260088820336360721961521942434460759670306061051120151685455593792572039734765180931659563594984135190884624002197688948606445532276991296126275705181384407161013008207964374321928866656460388019678065690033018360858156991201507941946180217306968638935177429969572996383545820848348413158808806061431806187020269131554040611795747154234647142674745708382547076811017315892703863356345433967773380005814658513110312267624411589733797807773010252988454329946499133488886861663427330040912636101894891402293860459262421340310579707413258608256513199086078106213934287096637076890921877693953662672836310911884927400549973500123117714573571145389494051249457081110006879314000095367179723681718051891314090648434270207412173520891256707651102581878571098483376974906320043275943624178086107917052237717891986488986016326227935241075818809504505817035958884571950755736503390194338436618473616729631683475869155000974306339161589010125780299445467115714941121983052421565119391821800661556197807985810740767901287179399703009723284813592599636311902010249967890326505070184987274020040345836645218465366595888801056316149434076273346907705124859721004748653788338566281812467 j.val
  caps := ![cap_adv330B3Span2p21_0_0,cap_adv330B3Span2p21_0_1,cap_adv330B3Span2p21_0_2,cap_adv330B3Span2p21_0_3,cap_adv330B3Span2p21_0_4,cap_adv330B3Span2p21_0_5,cap_adv330B3Span2p21_0_6]
  extra := asRow 0 0

private def leaf_adv330B3Span2p21_0_0 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 207776502559028271061503726162863959259108162702453344408899209891530489373839366595038825915243417660181872385475717909614211468355559800596632397630339556790561015281676086889283474678923417722077926427543820687560821545586260976820223208890624 (-44155196933091351/10000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_0_1 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 578016154612554472735781903397661416115548451120671188879395226453349322524934717895331408945521399448442789373245608076927106022233358175297151006447440252436267246073195903278600600180161451297431463680446162246293048236138187486604101836824705 (-2184931056516378802881/500000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_0_2 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 956294072017985744604271629920313254562813133007086984120388651118025144783013690116218489062998521719091532835952911104055899450619307082106321663125376097461650582374114633661703459567715934183935853684583163893288459546214867691069847494902017 (-2249341993462003041603/500000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_0_3 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 909607630356069931808586769331327222274402726797467533463654276269368218593716436182358953509199090361473562098839835729771475278086153773958779596908979572153088987152795650934731699746484292745037668920111903303232000777828128186843622646681859 (-556831514049277862547/125000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_0_4 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 1362420873561545840445576624359256433289294509943705128554245821111909316364516195352672290296892534289560792918268438395912417263089732428316913764326972955461523591016967243782131310908783396949619748255278601638461592012228600246736794166477060 (-448345874505864037101/100000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_0_5 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 1143968437816223467678242435788957827076102547982602347943199852676175151512860247366084032465505624706437435702989987339623376445278501092327157286124992331341196865874457076335432403370790805596586024282854722627641532730738710838362573169975557 (-562304566546982657733/125000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_0_6 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 285842255485037795197152222373914143864208161926943491962822228898422287663987022874808611367860103982624909761634631601815961508939193127124825448559613251524592893593529788295151875420321357516902474029255542083250499193156347617595799328637184 (-549612795409497279021/125000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_0_7 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 489745031643953577112446599956152293578751704933684874993914684261686499237282617754866703528652364361710284622865002547845359816611290424256103372981194569808325898602743103690278803386116232493809220978702196423578615659740863125277035227943041 (-2180913910051861912749/500000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_0_8 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 1900403857663323795649531152752815623010963561970488886161258861534155635398377775490601999023685864312807269216001502895810589716652505624727754932277234766781006072525313119633734462326863435307150183755369816708675636126876961672862407453528321 (-222889628670146697669/50000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_0_9 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 988269623588262843690931164446962451185502826575519317237814821002108268990804872955566663250070693690167841024372881200222160674522083343512702164328029214336709969150184239370264744390993702246382207319217948979143156505544088400720765677527301 (-4523983593228273/1000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_0_10 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 2148453499674757814602398753302407473750162820856853089274619348628328116510655750451197296394868405156542641902247790246042209771106240097571134775704921670652166693682682307561949230972779121082238411013761297637553882563099772522346783583813893 (-544803597118036411281/125000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_0_11 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 788521254843413787713214073673340381682820174890926213228952419574708254469080640455377509528960360542560565462201772078939226578364817493166786644977258334492004739125005914114008514837548735844148144915137022481601383725686928314788184852312325 (-2261491782494051073267/500000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_0_12 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 2630524036691857348307702980867277731899951124534376259257724107822491311279421893739220432334038198133194860380505632650734332436854550884778007646392817258142319393691134057573076081472750445095243954181743290308600736900045694831811657568043269 (-270115386435337112169/62500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_0_13 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 1930696308621789126067877903021116990309334275198694558916353632162787943333057276467593800706746081314099315113632899289996497129329404442776807149094986425332600389988181161641112361110909062730202260071117514964178286545006952597877338361254022 (-1125113996175562902951/250000000000000000000:ℚ) true)

private def tree_adv330B3Span2p21_0 : ChartTree 48 7 :=
  .split 1 true
    (.split 2 false
      (.split 0 false
        (.split 1 false
          (.split 0 true
            (.leaf leaf_adv330B3Span2p21_0_0)
            (.leaf leaf_adv330B3Span2p21_0_1))
          (.leaf leaf_adv330B3Span2p21_0_2))
        (.split 1 false
          (.split 0 true
            (.leaf leaf_adv330B3Span2p21_0_3)
            (.leaf leaf_adv330B3Span2p21_0_4))
          (.leaf leaf_adv330B3Span2p21_0_5)))
      (.split 0 false
        (.split 1 false
          (.split 0 true
            (.leaf leaf_adv330B3Span2p21_0_6)
            (.leaf leaf_adv330B3Span2p21_0_7))
          (.leaf leaf_adv330B3Span2p21_0_8))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv330B3Span2p21_0_9)
            (.leaf leaf_adv330B3Span2p21_0_10))
          (.split 1 false
            (.leaf leaf_adv330B3Span2p21_0_11)
            (.leaf leaf_adv330B3Span2p21_0_12)))))
    (.leaf leaf_adv330B3Span2p21_0_13)

private theorem support_adv330B3Span2p21_0 : ∀ j, ((model_adv330B3Span2p21_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p21_0_0_valid : leaf_adv330B3Span2p21_0_0.Valid model_adv330B3Span2p21_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv330B3Span2p21_0_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_0_1_valid : leaf_adv330B3Span2p21_0_1.Valid model_adv330B3Span2p21_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv330B3Span2p21_0_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_0_2_valid : leaf_adv330B3Span2p21_0_2.Valid model_adv330B3Span2p21_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_adv330B3Span2p21_0_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_0_3_valid : leaf_adv330B3Span2p21_0_3.Valid model_adv330B3Span2p21_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv330B3Span2p21_0_3 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_0_4_valid : leaf_adv330B3Span2p21_0_4.Valid model_adv330B3Span2p21_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv330B3Span2p21_0_4 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_0_5_valid : leaf_adv330B3Span2p21_0_5.Valid model_adv330B3Span2p21_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) leaf_adv330B3Span2p21_0_5 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_0_6_valid : leaf_adv330B3Span2p21_0_6.Valid model_adv330B3Span2p21_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv330B3Span2p21_0_6 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_0_7_valid : leaf_adv330B3Span2p21_0_7.Valid model_adv330B3Span2p21_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv330B3Span2p21_0_7 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_0_8_valid : leaf_adv330B3Span2p21_0_8.Valid model_adv330B3Span2p21_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 false true) leaf_adv330B3Span2p21_0_8 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_0_9_valid : leaf_adv330B3Span2p21_0_9.Valid model_adv330B3Span2p21_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_adv330B3Span2p21_0_9 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_0_10_valid : leaf_adv330B3Span2p21_0_10.Valid model_adv330B3Span2p21_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_adv330B3Span2p21_0_10 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_0_11_valid : leaf_adv330B3Span2p21_0_11.Valid model_adv330B3Span2p21_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 false false) leaf_adv330B3Span2p21_0_11 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_0_12_valid : leaf_adv330B3Span2p21_0_12.Valid model_adv330B3Span2p21_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 false true) leaf_adv330B3Span2p21_0_12 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_0_13_valid : leaf_adv330B3Span2p21_0_13.Valid model_adv330B3Span2p21_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B3Span2p21_0_13 (by decide +kernel)

private theorem valid_adv330B3Span2p21_0 : tree_adv330B3Span2p21_0.Valid model_adv330B3Span2p21_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv330B3Span2p21_0_0_valid,leaf_adv330B3Span2p21_0_1_valid⟩,leaf_adv330B3Span2p21_0_2_valid⟩,⟨⟨leaf_adv330B3Span2p21_0_3_valid,leaf_adv330B3Span2p21_0_4_valid⟩,leaf_adv330B3Span2p21_0_5_valid⟩⟩,⟨⟨⟨leaf_adv330B3Span2p21_0_6_valid,leaf_adv330B3Span2p21_0_7_valid⟩,leaf_adv330B3Span2p21_0_8_valid⟩,⟨⟨leaf_adv330B3Span2p21_0_9_valid,leaf_adv330B3Span2p21_0_10_valid⟩,⟨leaf_adv330B3Span2p21_0_11_valid,leaf_adv330B3Span2p21_0_12_valid⟩⟩⟩⟩,leaf_adv330B3Span2p21_0_13_valid⟩

theorem middlePrimal_replay_adv330B3Span2p21_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p21_0.orders model_adv330B3Span2p21_0.signs := by
    simpa only [model_adv330B3Span2p21_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p21_0.orders model_adv330B3Span2p21_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p21_0.orders model_adv330B3Span2p21_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p21_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p21_0_0_valid
    · exact cap_adv330B3Span2p21_0_1_valid
    · exact cap_adv330B3Span2p21_0_2_valid
    · exact cap_adv330B3Span2p21_0_3_valid
    · exact cap_adv330B3Span2p21_0_4_valid
    · exact cap_adv330B3Span2p21_0_5_valid
    · exact cap_adv330B3Span2p21_0_6_valid
  have hExtra : model_adv330B3Span2p21_0.extra.eval (chartPoint p X)≤model_adv330B3Span2p21_0.extra.bound := by
    simp only [model_adv330B3Span2p21_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p21_0.signs i (model_adv330B3Span2p21_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p21_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p21_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p21_0 valid_adv330B3Span2p21_0
private def cap_adv330B3Span2p21_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p21_1_2_valid : cap_adv330B3Span2p21_1_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p21_1_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B3Span2p21_1 : ChartReplay 64 12 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 18335524886593860740065847724625788294715722702091446128434656411193804711703602243373553139132873649581589359671246234211310634995695665472929455507400933162086956556264779060696304464210476526969055015043154459371242924551368912154013476355447861819041555531941807576770222187698655217336794381146803139940359 j.val
  caps := ![cap_adv330B3Span2p21_0_0,cap_adv330B3Span2p21_0_1,cap_adv330B3Span2p21_1_2,cap_adv330B3Span2p21_0_2,cap_adv330B3Span2p21_0_5]
  extra := asRow 0 0

private def leaf_adv330B3Span2p21_1_0 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 975653896562842985445872032828179200648254238009739819271660010050144992829381147184373905406636968731762549793005639836444203141443040834637893383022589683740531499014203028829939514443404819941961330092081217883207171473779988909735096231981312 (-447965545880714884803/100000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_1_1 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 1120208244684293532371628016665522033942430656464883395874783329377350330450449637478554687505477183759781630059068014798514809708995537625976456975023698885327961136057069272045322920714031902517399708220537815764882668496235547619461363530268802 (-53638195517622583083/12500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_1_2 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 1273935332253837426086290860413406346880207479080027447829590335188650121973803702669822473442965181734700792918345757106293585236669559467128559131041079850070530507135100838541070052492780274783541750182166058041907195649968821347145582698991876 (-222368314470884716413/50000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_1_3 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 1290320675376070788304325140589917566571486029658459041538259705821695949125794935819279467782977281021137302468803851587610050744906532651133633039024792460002377586116675934215553483463046732032701036844635009316897129787104213633158311187415556 (-1123812162018562808871/250000000000000000000:ℚ) true)

private def tree_adv330B3Span2p21_1 : ChartTree 12 5 :=
  .split 1 false
    (.split 0 false
      (.split 0 true
        (.leaf leaf_adv330B3Span2p21_1_0)
        (.leaf leaf_adv330B3Span2p21_1_1))
      (.leaf leaf_adv330B3Span2p21_1_2))
    (.leaf leaf_adv330B3Span2p21_1_3)

private theorem support_adv330B3Span2p21_1 : ∀ j, ((model_adv330B3Span2p21_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p21_1_0_valid : leaf_adv330B3Span2p21_1_0.Valid model_adv330B3Span2p21_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_adv330B3Span2p21_1_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_1_1_valid : leaf_adv330B3Span2p21_1_1.Valid model_adv330B3Span2p21_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv330B3Span2p21_1_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_1_2_valid : leaf_adv330B3Span2p21_1_2.Valid model_adv330B3Span2p21_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_adv330B3Span2p21_1_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_1_3_valid : leaf_adv330B3Span2p21_1_3.Valid model_adv330B3Span2p21_1 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv330B3Span2p21_1_3 (by decide +kernel)

private theorem valid_adv330B3Span2p21_1 : tree_adv330B3Span2p21_1.Valid model_adv330B3Span2p21_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv330B3Span2p21_1_0_valid,leaf_adv330B3Span2p21_1_1_valid⟩,leaf_adv330B3Span2p21_1_2_valid⟩,leaf_adv330B3Span2p21_1_3_valid⟩

theorem middlePrimal_replay_adv330B3Span2p21_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p21_1.orders model_adv330B3Span2p21_1.signs := by
    simpa only [model_adv330B3Span2p21_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p21_1.orders model_adv330B3Span2p21_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p21_1.orders model_adv330B3Span2p21_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p21_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p21_0_0_valid
    · exact cap_adv330B3Span2p21_0_1_valid
    · exact cap_adv330B3Span2p21_1_2_valid
    · exact cap_adv330B3Span2p21_0_2_valid
    · exact cap_adv330B3Span2p21_0_5_valid
  have hExtra : model_adv330B3Span2p21_1.extra.eval (chartPoint p X)≤model_adv330B3Span2p21_1.extra.bound := by
    simp only [model_adv330B3Span2p21_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p21_1.signs i (model_adv330B3Span2p21_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p21_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p21_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p21_1 valid_adv330B3Span2p21_1
private def cap_adv330B3Span2p21_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p21_2_1_valid : cap_adv330B3Span2p21_2_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p21_2_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B3Span2p21_2 : ChartReplay 64 73 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 399763969841270518055420304104379198729461129403778126196535531363121543286046319034234689003686809110624514840475754070922373331753121496219901368898826344694934698142812632196675310156601873818440383632540891806872119227384462040116139276758691447392678995384455912072688892899673614744823789120928948344113411043977286115145897641035080200990396301341487665219577547272440409180504701290775891196740662305380524977798093239775971457943627738241487950258811283036393721661764044360338804569922818871196973196526168270906845211843668179690767983807378096925764933311851979108680524425976076662655500928753186940185017844181372885454270273535942913857001220242396596975884017393171897440864417884031251937438477767632815989968109495256937147810802173166801428804440074580143782898011231346498465016372463779934454246377865257288786516731049418764212930631197546153482512383760676255299716428489391424844211000658495178579965257156945042513618387853505849237690035716590223160344702342031190560037182490239053685597486835152525997212692479984776708648591482355721775869078445873840829372103580884149120228830429901344652987251973768312594307371163252286850753566136727475238315393845879450081031440958698518825336747002901370902050578552831780490528868088306404604248672303106229211831842952843568539736041337171156931530988836680949120696382392418844154410619774214158161975137435603663754940981187057903338920651937110281073543493644175965434631198622752934150579093272708373299191544179454987596460461428850308850211535461959459575118055993884503204486023958449515475747342191207154220675253657003115175163753999065959157824015692076517214622942246413998507226616555804084972514516221888915906652977751667039684328589316672874704659043355617623633714934025590374153968544293654053843325261470631457801408548501398246504473318469132312245385705651599187213024400949813348080339765076507500 j.val
  caps := ![cap_adv330B3Span2p21_0_0,cap_adv330B3Span2p21_2_1,cap_adv330B3Span2p21_0_3,cap_adv330B3Span2p21_0_6,cap_adv330B3Span2p21_0_2,cap_adv330B3Span2p21_0_4,cap_adv330B3Span2p21_0_1,cap_adv330B3Span2p21_1_2,cap_adv330B3Span2p21_0_5]
  extra := asRow 0 0

private def leaf_adv330B3Span2p21_2_0 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 429961724040194591539327731391119201264826262049200018929210482031188219419985652397508153539695244557053973921441439044802067326526093501784150206138082403094461870402143253803066736932255852361897083357010774194728237402244875670951882711335168 (-109488221498872355247/25000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_2_1 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 3022879799568706361035497153728609192292119325199315526280431901930382063872425136942225639879180081149198111625835775337181554431991930414210410075207811051782620606171024476845873579870015246939856280114235809382274188053508539529400483075555586 (-110924573253823114857/25000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_2_2 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 3047779728276962787428893511800288078701984695093599388606021695682211525159801715934196796578115897640488818810637555803926207949433930530296608503860949000992118588073798350207174203364969046672487825747194410808853722310684082179595404814967041 (-112814281061522755419/25000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_2_3 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 2261713736044654574922241206472518155631715984193409342740964977378016501132177525749824457245636265567869517753096184335999337502056199532292504211701924150998658313626023552667247313243889641002545850126688610815270292940806207010331213421314307 (-45157293887035898919/10000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_2_4 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 2624425199803459369475622951832771871710163069351965405303756881975321638843399699022765091910380896811235333329669672501175067451994029972170667599347236411871461715193674123144241669928981748236022054236746208092676375676160921175331589404717186 (-2214749364517307949/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_2_5 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 1994294423748302532872747306342831980115187052521400975823195414862344371089513262474183394476867346425674820146819737003036866480828106585546252635953991805466367391180864408093167172221902009472056135323746723609922975045310549440664228631720066 (-279172131726844851/62500000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_2_6 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 2396942579465477671376892236277662166802797932732868862527570666174947564988229401085535068102459872742284341063095240466113026971640836491698100266529949622640938536097573355477462311735443733269811215969426207654786734540509945369045387436847234 (-21861005846977431/5000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_2_7 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 2063097913923071563866190483502745863803614487063610018430773590361380531115702140286498987538703007054322700134168737644747964595938562079258218156228379698245406377746786618813521286486476882734781179785625336307706015997559301050342441720938629 (-2195434839014540481/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_2_8 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 3439606139367407310882683065257123257748971153526559501528046008806825619998983208599185507289112929640053128225459895847221783762241262280792080509704808029399723010468062411635061518095991051808144337715006494223888794830774702226444206094483719 (-273681364237820263077/62500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_2_9 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 2722789821244381098225454951566282099039983703790216436641850279486618014773014522120148624872427242250331112456784146155559035916615869673483451498067053418420370265460329395299644968877925690951514259976241550943605352696002785123011665391227010 (-2165989299658170771/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_2_10 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 1725297058114387736743794205521113198908693823960575901056784086543022582431391276022722160382184544708381896915333211466745409787476423681820729878604206332497873778799861071202416897687667148886887903662166588889198046832183346991698902078976133 (-551038767927208368981/125000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_2_11 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 2425497101021579449435968018613373344795629464636951350724070179411892423590578789681849935387447030632299531638052033585350906590347961333585654219667680459511460856441181370088305717240914768653860392593946372826672242113948352422327612986737157 (-1103021631756660411/250000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_2_12 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 1413081998811017060847062121076481439943159237894516607842174546719237308147777815520898442055670766751776506404622781004482802400788457632721095467660140700551872768729203551656018560019714202542354503034784857818635747287618226074642608055275650 (-221143435645300609053/50000000000000000000:ℚ) true)

private def tree_adv330B3Span2p21_2 : ChartTree 73 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_adv330B3Span2p21_2_0)
            (.leaf leaf_adv330B3Span2p21_2_1))
          (.leaf leaf_adv330B3Span2p21_2_2))
        (.leaf leaf_adv330B3Span2p21_2_3))
      (.split 0 true
        (.split 2 false
          (.leaf leaf_adv330B3Span2p21_2_4)
          (.leaf leaf_adv330B3Span2p21_2_5))
        (.leaf leaf_adv330B3Span2p21_2_6)))
    (.split 2 false
      (.split 1 false
        (.leaf leaf_adv330B3Span2p21_2_7)
        (.split 2 true
          (.leaf leaf_adv330B3Span2p21_2_8)
          (.leaf leaf_adv330B3Span2p21_2_9)))
      (.split 1 false
        (.leaf leaf_adv330B3Span2p21_2_10)
        (.split 2 true
          (.leaf leaf_adv330B3Span2p21_2_11)
          (.leaf leaf_adv330B3Span2p21_2_12))))

private theorem support_adv330B3Span2p21_2 : ∀ j, ((model_adv330B3Span2p21_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p21_2_0_valid : leaf_adv330B3Span2p21_2_0.Valid model_adv330B3Span2p21_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B3Span2p21_2_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_2_1_valid : leaf_adv330B3Span2p21_2_1.Valid model_adv330B3Span2p21_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B3Span2p21_2_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_2_2_valid : leaf_adv330B3Span2p21_2_2.Valid model_adv330B3Span2p21_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_adv330B3Span2p21_2_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_2_3_valid : leaf_adv330B3Span2p21_2_3.Valid model_adv330B3Span2p21_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_adv330B3Span2p21_2_3 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_2_4_valid : leaf_adv330B3Span2p21_2_4.Valid model_adv330B3Span2p21_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false) leaf_adv330B3Span2p21_2_4 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_2_5_valid : leaf_adv330B3Span2p21_2_5.Valid model_adv330B3Span2p21_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true) leaf_adv330B3Span2p21_2_5 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_2_6_valid : leaf_adv330B3Span2p21_2_6.Valid model_adv330B3Span2p21_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true) leaf_adv330B3Span2p21_2_6 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_2_7_valid : leaf_adv330B3Span2p21_2_7.Valid model_adv330B3Span2p21_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false) leaf_adv330B3Span2p21_2_7 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_2_8_valid : leaf_adv330B3Span2p21_2_8.Valid model_adv330B3Span2p21_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false) leaf_adv330B3Span2p21_2_8 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_2_9_valid : leaf_adv330B3Span2p21_2_9.Valid model_adv330B3Span2p21_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true) leaf_adv330B3Span2p21_2_9 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_2_10_valid : leaf_adv330B3Span2p21_2_10.Valid model_adv330B3Span2p21_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false) leaf_adv330B3Span2p21_2_10 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_2_11_valid : leaf_adv330B3Span2p21_2_11.Valid model_adv330B3Span2p21_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv330B3Span2p21_2_11 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_2_12_valid : leaf_adv330B3Span2p21_2_12.Valid model_adv330B3Span2p21_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true) leaf_adv330B3Span2p21_2_12 (by decide +kernel)

private theorem valid_adv330B3Span2p21_2 : tree_adv330B3Span2p21_2.Valid model_adv330B3Span2p21_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv330B3Span2p21_2_0_valid,leaf_adv330B3Span2p21_2_1_valid⟩,leaf_adv330B3Span2p21_2_2_valid⟩,leaf_adv330B3Span2p21_2_3_valid⟩,⟨⟨leaf_adv330B3Span2p21_2_4_valid,leaf_adv330B3Span2p21_2_5_valid⟩,leaf_adv330B3Span2p21_2_6_valid⟩⟩,⟨⟨leaf_adv330B3Span2p21_2_7_valid,⟨leaf_adv330B3Span2p21_2_8_valid,leaf_adv330B3Span2p21_2_9_valid⟩⟩,⟨leaf_adv330B3Span2p21_2_10_valid,⟨leaf_adv330B3Span2p21_2_11_valid,leaf_adv330B3Span2p21_2_12_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B3Span2p21_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p21_2.orders model_adv330B3Span2p21_2.signs := by
    simpa only [model_adv330B3Span2p21_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p21_2.orders model_adv330B3Span2p21_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p21_2.orders model_adv330B3Span2p21_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p21_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p21_0_0_valid
    · exact cap_adv330B3Span2p21_2_1_valid
    · exact cap_adv330B3Span2p21_0_3_valid
    · exact cap_adv330B3Span2p21_0_6_valid
    · exact cap_adv330B3Span2p21_0_2_valid
    · exact cap_adv330B3Span2p21_0_4_valid
    · exact cap_adv330B3Span2p21_0_1_valid
    · exact cap_adv330B3Span2p21_1_2_valid
    · exact cap_adv330B3Span2p21_0_5_valid
  have hExtra : model_adv330B3Span2p21_2.extra.eval (chartPoint p X)≤model_adv330B3Span2p21_2.extra.bound := by
    simp only [model_adv330B3Span2p21_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p21_2.signs i (model_adv330B3Span2p21_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p21_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p21_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p21_2 valid_adv330B3Span2p21_2

private def model_adv330B3Span2p21_3 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1029452083400396430057174302412086571684821133108648012280295937267760570376224850174576824571751678373549715330742690260899560076 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B3Span2p21_3_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 2952460618240533825365737228212463422931745469831629563636278273609905836287911091024179517411297043908017869262291805067552187744996857555500288142729992177726179799198785123054495319573178924333771131105883624482133762923117934280055565000798208 (-225856923723065982501/50000000000000000000:ℚ) true)

private def tree_adv330B3Span2p21_3 : ChartTree 5 0 :=
  .leaf leaf_adv330B3Span2p21_3_0

private theorem support_adv330B3Span2p21_3 : ∀ j, ((model_adv330B3Span2p21_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p21_3_0_valid : leaf_adv330B3Span2p21_3_0.Valid model_adv330B3Span2p21_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B3Span2p21_3_0 (by decide +kernel)

private theorem valid_adv330B3Span2p21_3 : tree_adv330B3Span2p21_3.Valid model_adv330B3Span2p21_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B3Span2p21_3_0_valid

theorem middlePrimal_replay_adv330B3Span2p21_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p21_3.orders model_adv330B3Span2p21_3.signs := by
    simpa only [model_adv330B3Span2p21_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p21_3.orders model_adv330B3Span2p21_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p21_3.orders model_adv330B3Span2p21_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p21_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B3Span2p21_3.extra.eval (chartPoint p X)≤model_adv330B3Span2p21_3.extra.bound := by
    simp only [model_adv330B3Span2p21_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p21_3.signs i (model_adv330B3Span2p21_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p21_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p21_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p21_3 valid_adv330B3Span2p21_3
private def model_adv330B3Span2p21_4 : ChartReplay 64 33 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 78378569242913939837328788127483766020128817431877253523177484348056435917975086095072368318799114636862492889109329539506261482807838323265793102972423353462651728945675199826786980452331297103201191784429365497598604287668521897025628429056704149485826354492011390464992523524456650370832683047526269672906352785082808963095863866737239618508991131517892505195255769883187688431731040157045954652763769632953159089753978640412222186545920624832992121832590569438538183347384404892774059717882264010330509123497627395801835473048801075609448934281738405291809515566479494950383553425868355271000100498391350517927853561537537952792442422555711250413636741694824617377366435403404363134554052600793553127070054588379396931394181350503404987196545692345490619595160723752947161701510358977950691121745241496336093861191922665800916647062198440482791590717 j.val
  caps := ![cap_adv330B3Span2p21_0_0,cap_adv330B3Span2p21_2_1,cap_adv330B3Span2p21_0_6,cap_adv330B3Span2p21_0_2,cap_adv330B3Span2p21_0_1,cap_adv330B3Span2p21_1_2,cap_adv330B3Span2p21_0_3,cap_adv330B3Span2p21_0_4]
  extra := asRow 0 0

private def leaf_adv330B3Span2p21_4_0 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 1512662360774027842816557201089916709943077126301459673836514081451268669966400870695311538263409482820343210298377377861876743692448605226947181768035720402347217460444747022158137566557528756332466835566818698646461474681726608064309296761487616 (-112992574697367242793/25000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_4_1 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 1898746100715743018322532781018472357311577641442626860213230267899299484899864556261254425458304145893226558929990445060800067240202554221355579417970455464902594657633042816227331830516761620862499172219873169997899907983692603439413837601669376 (-1111029084321621705537/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_4_2 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 1818368370066720952445760276521694891222030942570663526073916504930499171047705004067396106346685517509024073060396970142805928250334295115329608606779629003563680027006688493440953160921592572224540388395331000327582912023120705419349758889934977 (-1093308207220512922353/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_4_3 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 2644711409509721807661935548039006479338973203893391478663115930732355042343845740630328303592994376818326285846091049268530622647632248582353883147142994794887309680159840568246187582873744317533529829920505882208838526407253231272520996542296324 (-220887956987474901279/50000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_4_4 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 2405820259274916174612428088865240421166166060842171252068556714911592472540375753308607353330834304379871690044558219210260710294478038710488968485522101075666241873875016313866466963118585123713235002783580081878801808223627690050982847398371458 (-44287634185400044647/10000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p21_4_5 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 1841874813993162058527903599880383712480792339299357771185450033614231286996605694028891283122404699749206043307104969406655944295396013737918030506767680681511340228361942716402249230683455222509770386677010876136216825849083316141375640786862343 (-560477481079974035061/125000000000000000000:ℚ) true)

private def tree_adv330B3Span2p21_4 : ChartTree 33 8 :=
  .split 0 false
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.leaf leaf_adv330B3Span2p21_4_0)
          (.leaf leaf_adv330B3Span2p21_4_1))
        (.leaf leaf_adv330B3Span2p21_4_2))
      (.leaf leaf_adv330B3Span2p21_4_3))
    (.split 0 true
      (.leaf leaf_adv330B3Span2p21_4_4)
      (.leaf leaf_adv330B3Span2p21_4_5))

private theorem support_adv330B3Span2p21_4 : ∀ j, ((model_adv330B3Span2p21_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p21_4_0_valid : leaf_adv330B3Span2p21_4_0.Valid model_adv330B3Span2p21_4 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false) leaf_adv330B3Span2p21_4_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_4_1_valid : leaf_adv330B3Span2p21_4_1.Valid model_adv330B3Span2p21_4 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_adv330B3Span2p21_4_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_4_2_valid : leaf_adv330B3Span2p21_4_2.Valid model_adv330B3Span2p21_4 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B3Span2p21_4_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_4_3_valid : leaf_adv330B3Span2p21_4_3.Valid model_adv330B3Span2p21_4 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) leaf_adv330B3Span2p21_4_3 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_4_4_valid : leaf_adv330B3Span2p21_4_4.Valid model_adv330B3Span2p21_4 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) leaf_adv330B3Span2p21_4_4 (by decide +kernel)
private theorem leaf_adv330B3Span2p21_4_5_valid : leaf_adv330B3Span2p21_4_5.Valid model_adv330B3Span2p21_4 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) leaf_adv330B3Span2p21_4_5 (by decide +kernel)

private theorem valid_adv330B3Span2p21_4 : tree_adv330B3Span2p21_4.Valid model_adv330B3Span2p21_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B3Span2p21_4_0_valid,leaf_adv330B3Span2p21_4_1_valid⟩,leaf_adv330B3Span2p21_4_2_valid⟩,leaf_adv330B3Span2p21_4_3_valid⟩,⟨leaf_adv330B3Span2p21_4_4_valid,leaf_adv330B3Span2p21_4_5_valid⟩⟩

theorem middlePrimal_replay_adv330B3Span2p21_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p21_4.orders model_adv330B3Span2p21_4.signs := by
    simpa only [model_adv330B3Span2p21_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p21_4.orders model_adv330B3Span2p21_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p21_4.orders model_adv330B3Span2p21_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p21_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p21_0_0_valid
    · exact cap_adv330B3Span2p21_2_1_valid
    · exact cap_adv330B3Span2p21_0_6_valid
    · exact cap_adv330B3Span2p21_0_2_valid
    · exact cap_adv330B3Span2p21_0_1_valid
    · exact cap_adv330B3Span2p21_1_2_valid
    · exact cap_adv330B3Span2p21_0_3_valid
    · exact cap_adv330B3Span2p21_0_4_valid
  have hExtra : model_adv330B3Span2p21_4.extra.eval (chartPoint p X)≤model_adv330B3Span2p21_4.extra.bound := by
    simp only [model_adv330B3Span2p21_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p21_4.signs i (model_adv330B3Span2p21_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p21_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p21_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p21_4 valid_adv330B3Span2p21_4

private def model_adv330B3Span2p21_5 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 14262394663592809227899613828615121027826743330797990410926364465146593548977493264242038833292842072716 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B3Span2p21_5_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2562426053700406241852291294225918142522384386087696352018044507336605623839723404693045724045865222657929166307026094025004809101895098038653277506567148010634368516615576109484651172001471902934082775110350016653400011990109330256699830201286656 (-11248304007759927201/2500000000000000000:ℚ) true)

private def tree_adv330B3Span2p21_5 : ChartTree 4 0 :=
  .leaf leaf_adv330B3Span2p21_5_0

private theorem support_adv330B3Span2p21_5 : ∀ j, ((model_adv330B3Span2p21_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p21_5_0_valid : leaf_adv330B3Span2p21_5_0.Valid model_adv330B3Span2p21_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p21_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B3Span2p21_5_0 (by decide +kernel)

private theorem valid_adv330B3Span2p21_5 : tree_adv330B3Span2p21_5.Valid model_adv330B3Span2p21_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B3Span2p21_5_0_valid

theorem middlePrimal_replay_adv330B3Span2p21_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p21_5.orders model_adv330B3Span2p21_5.signs := by
    simpa only [model_adv330B3Span2p21_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p21_5.orders model_adv330B3Span2p21_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p21_5.orders model_adv330B3Span2p21_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p21_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B3Span2p21_5.extra.eval (chartPoint p X)≤model_adv330B3Span2p21_5.extra.bound := by
    simp only [model_adv330B3Span2p21_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p21_5.signs i (model_adv330B3Span2p21_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p21_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p21_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p21_5 valid_adv330B3Span2p21_5
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B3Span2p21_0 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p21_1 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p21_2 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p21_3 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p21_4 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p21_5 p ha hb X h

#print axioms solution
