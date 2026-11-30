-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p32
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:22:15.01369+00:00
-- url     : https://prove2.me/submissions/22105dfc-b867-4e45-8dae-2fc47d9f7486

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
private def cap_Hlawka330_advB3Span2Cap64p32_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p32_0_0_valid : cap_Hlawka330_advB3Span2Cap64p32_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p32_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p32_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p32_0_1_valid : cap_Hlawka330_advB3Span2Cap64p32_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p32_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p32_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p32_0_2_valid : cap_Hlawka330_advB3Span2Cap64p32_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p32_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p32_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p32_0_3_valid : cap_Hlawka330_advB3Span2Cap64p32_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p32_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p32_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p32_0_4_valid : cap_Hlawka330_advB3Span2Cap64p32_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p32_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p32_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p32_0_5_valid : cap_Hlawka330_advB3Span2Cap64p32_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p32_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p32_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p32_0_6_valid : cap_Hlawka330_advB3Span2Cap64p32_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p32_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p32_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p32_0_7_valid : cap_Hlawka330_advB3Span2Cap64p32_0_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p32_0_7) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p32_0 : ChartReplay 64 75 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 182391321780964423710011790891826043205197130636688902612302546663763790953893521014563206869442836390850269517483606979911661721744567305118038414819815748315208623570269375719954080301807165955389901024876843130973824307220436562258622938493821617875463622630298847474875602484608791458748530918228416620603663213124855336925977705044187124481992145536211801959168897603971223435492617491887473132697849100588628429194848380832276480373786666946929004064832754471969617842277506657549840790578169307113178373811369377966490546542251330748263802099961761477067666956802884775397077535824698171251718678283858257933379958595670311458643128527729578449228140967898141975054383625860113215511198142794660855551769101660799829309377897335858485561408401131655860252034341900039549404196374351529468856674660283432894730114165929898560859236510212913468720714137792902811546130130982379213367182707215332655590570999690670609640171103319892168839339240144924614650509535616803442875912080935096571629316739399809223947344186485130914354033801405878705007804313762131760612384178635585179032024020233614066656231003184994641766080882744994141610853026355513716359261838107927454952736435631965724182582544896380795733160802154347487405299132286526074893734587323273257995266669161429116075843450452137953324581856713075185289629655852347710224359625947558669001891554504795801167900890658536355718546324750623216443710011904530035816748042764427923393562595373871974930610086311853153660881952831923202792304142328455722734004948689704021680891286278871067928368821217193347470431571702027979365646565757600493186045941451470201162883527480804811451860484789664159024770337176943613640388325701923257720652935986645170317754139808438615798769933263946117571032538393070506446535274622742974134339476790000631124694271471662567207203848866258844527903693272180373088060206861830337885825347138805884279866916900822317023475750428225968637365241102 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p32_0_0,cap_Hlawka330_advB3Span2Cap64p32_0_1,cap_Hlawka330_advB3Span2Cap64p32_0_2,cap_Hlawka330_advB3Span2Cap64p32_0_3,cap_Hlawka330_advB3Span2Cap64p32_0_4,cap_Hlawka330_advB3Span2Cap64p32_0_5,cap_Hlawka330_advB3Span2Cap64p32_0_6,cap_Hlawka330_advB3Span2Cap64p32_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p32_0_0 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 233144129967116206682597313905971071883853840597433363010567955825620987931229290249225098888312003791665064781982398918450122241769178195187033871793549437891481351031689890751238969215593227176646935321813478885757665829125904831205597531336960 (-1104034978953632499867/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_1 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 2299839306723488332494147824971788114938191367753474624474483281348574543396917355996428827279516263059301645868357196580488837445896236125062504197043025883670912249695819916909396834628607708397565522969589298205328921651631405434029399594143874 (-1110771027048918918819/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_2 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 182017962804813315388761716625807832928050198251975830636786195052826970947862246340223985961564126048684192771600357095141115484342452117648027039662424209539303439958454234605881249171562730655563918869189851359811102585419660692842143207993602 (-1124204302956964018683/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_3 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 1815353594041255160959192564741044426966501250599852812427482836135987718515618337894416224158412782835637178732883347069793691575492792189286337598900613897461488387824939952843894276692500174752434761868380391735704156982160891088830736182272130 (-13770422078244186759/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_4 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 1817768405049350195913542688632738093230318579259620041632889759207783548095698303220864540060559472072786196052143967362151256804577747940048610802149297315769023929338126983811953105820587465722799356591231744659064902504422496204702706344026242 (-219846877703462261079/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_5 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 2043201861201927049006025861017067459587755237507172651970333078601008271830361983089995147349332693839802808989377244270903961918732114515213595971419021896449807939958447055132981895795255810199593482679408689831735929629080495580120882413957250 (-219527737213248788967/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_6 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 2031537029500339085823818969657833985420357473438841052747777124340478337430325349737795353497633333362957300778661960361748506089296414095835954081571400002969182950712411574483796921622924614003592328518766008764966420181902328706717114453676162 (-548180357237950099107/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_7 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 656547340155365123996280521992336610393358361814289002100659499377635275595600207376044996656367873116133990014866572743517331186891878095179798893031345701882506632569467958887474009618060066947869568144556217026923330655014756530955307872755970 (-2254194539590659347529/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_8 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 1058619650313626147365477281894934797922278392156922969532630639716353876209609675981320702039202971539284744042687874051436591484667738000536019329246377336338326794485989677537495980368052143873956538564177520438869316091094862692998912447406338 (-109100528607569021373/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_9 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 2156813132066010429391798869532208894056027696314844843959525621705913993417117474794688921910262963138831280133567113907492820941911799903129671470391062697002693561595337066578733432639499407913585144561265032527768298963498193290999000547213442 (-221396026378451901219/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_10 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 644831326233618742065878512443064902182385058066763552111108184876093829665033210039661642124875605539720189696334547357212394773319902819248555188304440142887756290149147407383128368392118778481919546467035998944485444632271016079590181612937477 (-281531595697025644563/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_11 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 2180919775432204725293149286745583915626398022157190529872276203846708052780921710424059188961066789840741361500820099273762788857445355511207378438113191399599950779233286539477090881072678085110693495292540047919076942451998786850942731130024064 (-4422154102135233/1000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_12 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 1003894760971285126369380271388552462791967670949858935520360065839392127038060161202597983550389428064715719955393967848018723948276347030217002049001351452046802781321058545233391340673320097479927248413067563078734973100471265845984689232175360 (-2256782530611196396107/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_13 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 373432772136720049918901092893544190080358089444457476187572255137509639404666456021766620847031768543191945901477439676338275375932894199783249937942910150327055520476776849873204686479623800320025755295705182120140361405577713998603393947889921 (-2257409903088516248109/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_14 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 702693568460492914029707248965029726880391290568456212137822703552082763966864213454797329274008796094012972695365312108483274202069843302052009153613866896260666856736756991348736986540863739228955201551661282709780238476367349840650761454735490 (-226271173947299322141/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_15 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 313557076067362239168197750884956323763224661535282167218181249477978609885460189447537232858478673519860042116355708189633123343185365462255386827268596733481388374157490176473439653378113725153344062024839567603753093319105672543536940797886983 (-559655804332793237769/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_16 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 441888874387694779739878429373450949767903067572133372908069693333062446983348137064493375876439736487112676762904160444556761841222880434557511203416138492109210132697005867934790912776994317587094375021211243628491799005501491500535027705573504 (-1130613023630015400027/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_17 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 643444301090785776264463386010292777752831879626712749659308600589338422424498453976902656667148617150037319717064267067909250017062641875745608894675142443976586474630168698189978548554119756155350327063562724574124348049784594841541018093113601 (-89444362381076598741/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_18 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 724844191467892435230955718496950589610942790705315212484698012895050713598018002562358765712311156579405099655274986612813215110942725251177280027380515726231606698522697042495621740995141458892325188911894703094773588431819116828707359175110916 (-564904907370143847273/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_0_19 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 517978550817747821144623994151837537403747077932076468587914254820725985987552263899581794253140474881340768919948921916188360815166288287325356640039623740566321111999681654611935246137542598926155438255564115683908407650215991046154113921286663 (-224176772251931613249/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p32_0 : ChartTree 75 8 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_2))
      (.split 2 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_4))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_5)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_6))))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_7)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_8))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_9))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_10)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_11)))
      (.split 2 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_12)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_13))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_14))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_15))
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_16)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_17))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_18))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_0_19))))

private theorem support_Hlawka330_advB3Span2Cap64p32_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p32_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_0.Valid model_Hlawka330_advB3Span2Cap64p32_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p32_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_1.Valid model_Hlawka330_advB3Span2Cap64p32_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p32_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_2.Valid model_Hlawka330_advB3Span2Cap64p32_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p32_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_3.Valid model_Hlawka330_advB3Span2Cap64p32_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p32_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_4.Valid model_Hlawka330_advB3Span2Cap64p32_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p32_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_5.Valid model_Hlawka330_advB3Span2Cap64p32_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p32_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_6.Valid model_Hlawka330_advB3Span2Cap64p32_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p32_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_7.Valid model_Hlawka330_advB3Span2Cap64p32_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p32_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_8.Valid model_Hlawka330_advB3Span2Cap64p32_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p32_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_9.Valid model_Hlawka330_advB3Span2Cap64p32_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p32_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_10.Valid model_Hlawka330_advB3Span2Cap64p32_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p32_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_11.Valid model_Hlawka330_advB3Span2Cap64p32_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p32_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_12.Valid model_Hlawka330_advB3Span2Cap64p32_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p32_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_13.Valid model_Hlawka330_advB3Span2Cap64p32_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p32_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_14_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_14.Valid model_Hlawka330_advB3Span2Cap64p32_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p32_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_15_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_15.Valid model_Hlawka330_advB3Span2Cap64p32_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p32_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_16_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_16.Valid model_Hlawka330_advB3Span2Cap64p32_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p32_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_17_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_17.Valid model_Hlawka330_advB3Span2Cap64p32_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p32_0_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_18_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_18.Valid model_Hlawka330_advB3Span2Cap64p32_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p32_0_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_0_19_valid : leaf_Hlawka330_advB3Span2Cap64p32_0_19.Valid model_Hlawka330_advB3Span2Cap64p32_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p32_0_19 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p32_0 : tree_Hlawka330_advB3Span2Cap64p32_0.Valid model_Hlawka330_advB3Span2Cap64p32_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p32_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p32_0_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p32_0_2_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p32_0_3_valid,leaf_Hlawka330_advB3Span2Cap64p32_0_4_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p32_0_5_valid,leaf_Hlawka330_advB3Span2Cap64p32_0_6_valid⟩⟩⟩,⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p32_0_7_valid,leaf_Hlawka330_advB3Span2Cap64p32_0_8_valid⟩,leaf_Hlawka330_advB3Span2Cap64p32_0_9_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p32_0_10_valid,leaf_Hlawka330_advB3Span2Cap64p32_0_11_valid⟩⟩,⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p32_0_12_valid,leaf_Hlawka330_advB3Span2Cap64p32_0_13_valid⟩,leaf_Hlawka330_advB3Span2Cap64p32_0_14_valid⟩,leaf_Hlawka330_advB3Span2Cap64p32_0_15_valid⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p32_0_16_valid,leaf_Hlawka330_advB3Span2Cap64p32_0_17_valid⟩,leaf_Hlawka330_advB3Span2Cap64p32_0_18_valid⟩,leaf_Hlawka330_advB3Span2Cap64p32_0_19_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p32_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p32_0.orders model_Hlawka330_advB3Span2Cap64p32_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p32_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p32_0.orders model_Hlawka330_advB3Span2Cap64p32_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p32_0.orders model_Hlawka330_advB3Span2Cap64p32_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p32_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p32_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p32_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p32_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p32_0.signs i (model_Hlawka330_advB3Span2Cap64p32_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p32_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p32_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p32_0 valid_Hlawka330_advB3Span2Cap64p32_0
private def cap_Hlawka330_advB3Span2Cap64p32_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p32_1_1_valid : cap_Hlawka330_advB3Span2Cap64p32_1_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p32_1_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p32_1 : ChartReplay 64 34 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 7809097679431598915346940983921347413907259097968049970349475417514812020796799398159017045051677182140776519316979138860956686350499261819490446822071120669453496456037575087192170239874716004740786334487078541431288642884924598476087661233253005960248367877227012167584980361870391310224347323566153018703527487848882207187603904812815741781292079430358063722758441274412022714934282869423528616521796717673726734499211015368062512484731003670053148786364757381428265071944009218381580105718626379733528088105086002961291535091476767296970314145263097213832845181913104173104736529773393570585599536619035453803735592411765853819346702179355685960760288413486496945524810634674147378977478021229424532850308987806775170602061569107423243242435557577307922111474944356528013626501516711816032012200721270294683211657279933653232571794562869475357729458987329541808407586497607025 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p32_0_0,cap_Hlawka330_advB3Span2Cap64p32_1_1,cap_Hlawka330_advB3Span2Cap64p32_0_1,cap_Hlawka330_advB3Span2Cap64p32_0_3,cap_Hlawka330_advB3Span2Cap64p32_0_7,cap_Hlawka330_advB3Span2Cap64p32_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p32_1_0 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 311008279644256255897458556343925477466183128928753949089731006584877869430603928507485516784233571784523810696139799586961297592161485620786400332466645632460445494672631324045139648070352735262730131728745313690686299621034798635892482552144128 (-1104669166628694192831/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_1_1 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 3736626122171745159637959851473254329509761701479488635126507159879105048976292674362294060143104908015195848059057588916613530751836305314570595075815287496784200251590003859011181981148890043754995394881406993544324906410778501402413745423249536 (-215186167481889027351/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_1_2 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 741377272784904246835101413274858165781954956414286164804592894096609245651362305134529167836053460209105234852130255487009401184874970340469829766476136588808781727844444943480098577104432732581477619933586695403147048265228414637822494078558338 (-222833328748409343831/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_1_3 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 1042575886649489794711929244004825343653761963975990634173647099971180123039208874255870438380160046096479198609639916883159588264133834106938479254004354028720255578514809262480941495718973591093956439903862575102670766786280152896348392283947138 (-1749049428290070843/390625000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_1_4 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 681074328900145155165945092421470394794290803761904307939052366219873907321452404397798959024471837788082612380825932786344390527862350477106192158065654206339482896835456546125411805481597699206222707699546654720300571537694445883354816098295938 (-1118076702042890641557/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_1_5 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 916361235005459176055078711016375614750690004672400631831154614683405103561284964503939710868227889299258390018279982656105960386424777250183792389743403185492406253025197625354793445092962164481963881553501057569770324019860483686579925269274754 (-556631448519843620841/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_1_6 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 2144115591629130617958124553566461231781151107840886278713881576046467624850689956079007734305127420782583944309396864007187247422040049797695335662149888151330183884016220827612397200631557671846368284032813053909965156399655842102794684391366786 (-1069767755569366482063/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_1_7 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 3210516058706337755474120183553554819371083624489393467138507760080286733817193565719108899329707506498762176317693942853095571932570095657532347314452463967729499922957633980537178603336145329112043386501329319046744459694097645571601072035418242 (-560086478552441151033/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p32_1 : ChartTree 34 6 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_1_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_1_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p32_1_2))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p32_1_3)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p32_1_4)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p32_1_5))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_1_6))))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p32_1_7)

private theorem support_Hlawka330_advB3Span2Cap64p32_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p32_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p32_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p32_1_0.Valid model_Hlawka330_advB3Span2Cap64p32_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p32_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p32_1_1.Valid model_Hlawka330_advB3Span2Cap64p32_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p32_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p32_1_2.Valid model_Hlawka330_advB3Span2Cap64p32_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p32_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p32_1_3.Valid model_Hlawka330_advB3Span2Cap64p32_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p32_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p32_1_4.Valid model_Hlawka330_advB3Span2Cap64p32_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p32_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p32_1_5.Valid model_Hlawka330_advB3Span2Cap64p32_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p32_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p32_1_6.Valid model_Hlawka330_advB3Span2Cap64p32_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p32_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p32_1_7.Valid model_Hlawka330_advB3Span2Cap64p32_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p32_1_7 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p32_1 : tree_Hlawka330_advB3Span2Cap64p32_1.Valid model_Hlawka330_advB3Span2Cap64p32_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p32_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p32_1_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p32_1_2_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p32_1_3_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p32_1_4_valid,leaf_Hlawka330_advB3Span2Cap64p32_1_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p32_1_6_valid⟩⟩⟩,leaf_Hlawka330_advB3Span2Cap64p32_1_7_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p32_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p32_1.orders model_Hlawka330_advB3Span2Cap64p32_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p32_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p32_1.orders model_Hlawka330_advB3Span2Cap64p32_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p32_1.orders model_Hlawka330_advB3Span2Cap64p32_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p32_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_1_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p32_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p32_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p32_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p32_1.signs i (model_Hlawka330_advB3Span2Cap64p32_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p32_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p32_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p32_1 valid_Hlawka330_advB3Span2Cap64p32_1
private def model_Hlawka330_advB3Span2Cap64p32_2 : ChartReplay 64 67 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2209029209362572583928929880287195369809024020131299045516347547012080430930480600328761425345654832753673865225232739245268562804976247787187250032233278947290280977254776613867319076603065830961628468957328737101251901198772312178652405109148171158626755510062662495421259378248507678684450971328046983371219881856059508417999233948737600849996816826744721832008009123438519639184663939882390031613948583801453478897307638820556510302963662061241177993079833255799285606833759994076237514763040344981525961767619306932955418781378257163500476305312874010425124820992415576395403508099715148063885224824192125280911879195594333363174019774182674917179485937932198403613171426348412687266559304247055383337344500746852948423408432767245431533095082366980031445144068160299686653341469091082969704172252502657565848872952630156816565349020029545142485363922278055879962312705252949400565439100000521825087337426820183683056045664032699244792922531898814324137071092248197776351264735776908146020217119657209981384863734228077916680451428225352937645274983926384965360483024320168836109451758015464198586617258707363469352567363659773849614410607640802023093613500878595315687132097508650136292169866439757071199752733000200965219190405482531638720168862729454958061205377586755865043199855414658668541303069565945489486286821685684168610634159177605716265959981336234297452397912755977522217515008704056174092520459786210520655977387281982288092017781274622423404356471069372855068706489968463301216283951210805839073474520204874832284835977018948079163555510377835628611225449635691668175294579029353589509227655242903503463989409629595524565519681664570633045986388988926226541641415964842543315182322991034307288784665780175835938224 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p32_0_0,cap_Hlawka330_advB3Span2Cap64p32_0_1,cap_Hlawka330_advB3Span2Cap64p32_0_5,cap_Hlawka330_advB3Span2Cap64p32_0_6,cap_Hlawka330_advB3Span2Cap64p32_0_3,cap_Hlawka330_advB3Span2Cap64p32_0_7,cap_Hlawka330_advB3Span2Cap64p32_0_2,cap_Hlawka330_advB3Span2Cap64p32_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p32_2_0 : ReplayLeaf 67 8 := (decodeReplayLeaf 16 156839904963298604477150474039743209959582332311131529622975575144034852683674015610120121498236194810861291594816158118581200864297786543603622994342649065801789831648461842821651079732192134466253133136681028627386628697464470133593556715180288 (-11090457031765634259/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_2_1 : ReplayLeaf 67 8 := (decodeReplayLeaf 16 1376041439105683365909352535407546042403849576720707272066661246615064885316151468082467702473461801430443960367612464490209977098398526873629950174037936805237260050340979551238912509604671294430490708557900045126374264602325886210796090066698497 (-225569860039106132109/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_2_2 : ReplayLeaf 67 8 := (decodeReplayLeaf 16 1195936025049774298696312777680782353324739561985302581065708302154475522882576876590254166899387908833737736916411279371578134916891179944143083933745895285458083175827367440268904223135660197765877444722446027434655236925158266239016140968788225 (-1125518582781143091459/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_2_3 : ReplayLeaf 67 8 := (decodeReplayLeaf 16 523469113717665315654626919694038411633758271460316306909391831788066754172827441801365355991897287571412714455645903801899716851906405286380455387384465879801885522786634921150511732658272688292536143800321393197396143894495657522761038643204226 (-448501001082329711817/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_2_4 : ReplayLeaf 67 8 := (decodeReplayLeaf 16 853487901791482054178143577637664121090413335521688401322545568791842879356844334983974400673305153254823547792385222651462272102425498907121717477833761442765259786195210563867529668015140900945755862562653806469751901999530447982834321502957697 (-1115038532201640254073/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_2_5 : ReplayLeaf 67 8 := (decodeReplayLeaf 16 1475766439678638017805560817520993090242812971810447268704998255246662459130704474123714212213010431550351737785425637010116298823876747768396976485344603269035593799193597710342610547579406596698631368618289472773434730714131087694733425834107141 (-561135475065710367513/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_2_6 : ReplayLeaf 67 8 := (decodeReplayLeaf 16 1190811603864243855083815138117306531373610548504676963651421481695906653925776801768561795038979158820598750209346093627837990692721155307156819045815366123166556566204047174344095187096771881418553137256426271216642434889944293714284361328632069 (-2144779497741818571999/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_2_7 : ReplayLeaf 67 8 := (decodeReplayLeaf 16 2939599450980733529281266035718513298884701444370942885866503122041540403551688760652933511528732473286731371090018177609485578152146870552490198142746918023120541101343358354900396500375537260410386327374006391219237842177734616485850268836475141 (-1119064183031201421039/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_2_8 : ReplayLeaf 67 8 := (decodeReplayLeaf 16 1137410784231593861157736635754247598149783018544022721858590676793803187821156196307371696751211136011172292577044428934197176127741239507799796685146341863563639232160316760948569473564481756384324832626194729432020341779450248701404354976370949 (-563745894389389674603/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_2_9 : ReplayLeaf 67 8 := (decodeReplayLeaf 16 453929354933622088764924766770730806562374508321551984296647251224896607009215302375084131472591208656329582121860676057395385636131442763480879721044018738552694387632992473208896843960721636028976767609147186723757629496567400674379205865165056 (-22277610301245759/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_2_10 : ReplayLeaf 67 8 := (decodeReplayLeaf 16 990044878243291544770874929225573506835271362804724562444719414902074319161009330768537454878528412387770504275212884136263027895685292965729753259826045256704764188932786561474645537032812886984513799930361027004773818132881522276910833908260994 (-563343266130156998289/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_2_11 : ReplayLeaf 67 8 := (decodeReplayLeaf 16 538690393429665004142941847572826372603802126588451451660022515208277577750253616185685435698322703576145384763444652299780159417882487591421195055289200793575405275824116963621682457027872183995057191730660000777128229858150815445624076542865538 (-45019737041836879083/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_2_12 : ReplayLeaf 67 8 := (decodeReplayLeaf 16 518075132839299187557484569810006153754740874712438551412200328260398512098921521601311159404055423946727482991608178173927886318869151496049126852976296477163926978155230773878793119542930664811866480585399395068234511731100056950006196927426822 (-69945363283196339373/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_2_13 : ReplayLeaf 67 8 := (decodeReplayLeaf 16 764614261206234811730419275284677010606608868814613593545501710792587727497299836594056390949807221916006641074318181746931882186598857688619531773671357611869140850173037436920439747384140384045315142685956625031301173736550674143232166846005378 (-1126869052257518778717/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_2_14 : ReplayLeaf 67 8 := (decodeReplayLeaf 16 977024329810387812261834404481836871595208408332076573594889256958937783922850068484064216874394638840051361076734283688765573060138765606201262334731022693269058857317121217537899419866993263915650149999723235757025502440088875829366504470749314 (-1127841117610538062941/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p32_2 : ChartTree 67 8 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_2_0)
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p32_2_1)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p32_2_2)))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p32_2_3))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p32_2_4)
        (.split 2 true
          (.split 1 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p32_2_5)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p32_2_6))
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p32_2_7)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p32_2_8)))))
    (.split 0 true
      (.split 1 true
        (.split 2 false
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p32_2_9)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p32_2_10))
          (.split 2 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p32_2_11)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p32_2_12)))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p32_2_13))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p32_2_14))

private theorem support_Hlawka330_advB3Span2Cap64p32_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p32_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p32_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p32_2_0.Valid model_Hlawka330_advB3Span2Cap64p32_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p32_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p32_2_1.Valid model_Hlawka330_advB3Span2Cap64p32_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p32_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p32_2_2.Valid model_Hlawka330_advB3Span2Cap64p32_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p32_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p32_2_3.Valid model_Hlawka330_advB3Span2Cap64p32_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p32_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p32_2_4.Valid model_Hlawka330_advB3Span2Cap64p32_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p32_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_2_5_valid : leaf_Hlawka330_advB3Span2Cap64p32_2_5.Valid model_Hlawka330_advB3Span2Cap64p32_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p32_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_2_6_valid : leaf_Hlawka330_advB3Span2Cap64p32_2_6.Valid model_Hlawka330_advB3Span2Cap64p32_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p32_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_2_7_valid : leaf_Hlawka330_advB3Span2Cap64p32_2_7.Valid model_Hlawka330_advB3Span2Cap64p32_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p32_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_2_8_valid : leaf_Hlawka330_advB3Span2Cap64p32_2_8.Valid model_Hlawka330_advB3Span2Cap64p32_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p32_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_2_9_valid : leaf_Hlawka330_advB3Span2Cap64p32_2_9.Valid model_Hlawka330_advB3Span2Cap64p32_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p32_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_2_10_valid : leaf_Hlawka330_advB3Span2Cap64p32_2_10.Valid model_Hlawka330_advB3Span2Cap64p32_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p32_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_2_11_valid : leaf_Hlawka330_advB3Span2Cap64p32_2_11.Valid model_Hlawka330_advB3Span2Cap64p32_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p32_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_2_12_valid : leaf_Hlawka330_advB3Span2Cap64p32_2_12.Valid model_Hlawka330_advB3Span2Cap64p32_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p32_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_2_13_valid : leaf_Hlawka330_advB3Span2Cap64p32_2_13.Valid model_Hlawka330_advB3Span2Cap64p32_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p32_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_2_14_valid : leaf_Hlawka330_advB3Span2Cap64p32_2_14.Valid model_Hlawka330_advB3Span2Cap64p32_2 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p32_2_14 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p32_2 : tree_Hlawka330_advB3Span2Cap64p32_2.Valid model_Hlawka330_advB3Span2Cap64p32_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p32_2_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p32_2_1_valid,leaf_Hlawka330_advB3Span2Cap64p32_2_2_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p32_2_3_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p32_2_4_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p32_2_5_valid,leaf_Hlawka330_advB3Span2Cap64p32_2_6_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p32_2_7_valid,leaf_Hlawka330_advB3Span2Cap64p32_2_8_valid⟩⟩⟩⟩,⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p32_2_9_valid,leaf_Hlawka330_advB3Span2Cap64p32_2_10_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p32_2_11_valid,leaf_Hlawka330_advB3Span2Cap64p32_2_12_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p32_2_13_valid⟩,leaf_Hlawka330_advB3Span2Cap64p32_2_14_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p32_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p32_2.orders model_Hlawka330_advB3Span2Cap64p32_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p32_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p32_2.orders model_Hlawka330_advB3Span2Cap64p32_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p32_2.orders model_Hlawka330_advB3Span2Cap64p32_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p32_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p32_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p32_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p32_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p32_2.signs i (model_Hlawka330_advB3Span2Cap64p32_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p32_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p32_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p32_2 valid_Hlawka330_advB3Span2Cap64p32_2
private def model_Hlawka330_advB3Span2Cap64p32_3 : ChartReplay 64 26 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 5601376198636099479069274702797738925634625949997556257228398248279976034941316914919812428426295398374766485024357069174520521053700714125172669001710212656611160853537808492199211171652411061531748950161485249867996676969774655825711872841864462590961108047144532294802102691919594088166637865240900446717288575093056027320621542987929462670133005497199825273379011624439643758483784969051171169095195556072277970387686107210561908654958375040754272409124509631154620194051124501588965273162242667701012190946115266959374997144962373008087092444862107845810180997602342788497543071081215955298392443139902066074275891374236241516134936674890855842203654398177576330727355 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p32_0_0,cap_Hlawka330_advB3Span2Cap64p32_1_1,cap_Hlawka330_advB3Span2Cap64p32_0_1,cap_Hlawka330_advB3Span2Cap64p32_0_3,cap_Hlawka330_advB3Span2Cap64p32_0_6,cap_Hlawka330_advB3Span2Cap64p32_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p32_3_0 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 228642907661745049145548919556040742915857769085920081321827663195899885728270353493973972595496106198244644720096334669078993757040958033208053031829129743314590030468365773458978472899671064444086758295907433992123014317413385793489610938523904 (-1105770096854932789671/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_3_1 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 1808911172081043601232578037101166795503171394110466690718905886950721430847346039698057332508932530714342429671010560205341674843170101079964923836387015457949245337893688417791639351302780666674938010083700246136152338809000003742184384199946369 (-1104299677475912679/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_3_2 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 514151709612696572598020404255444462151009509821614838820522316503820854006085881411720392900182894016944982394218709420725349820336611803174457722449555834918650297784467943310918171455629603599702944528455181674516452104759514133306217478307970 (-44474444499929061/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_3_3 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 1580690668224042454389572217896658690625189357800275731211082498856349105399765788669907551778240988424990723543552895522209869755021338703821133451810748597996088451404161613275372579107286922963682213436960123918382732806739819154323843850350722 (-223782664154631609351/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_3_4 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 1126450626211518380697028846407386816303795060994433792300434188849799532297827821744173753376676915296526899451030707317349275127475160109745188693593785641992919698867792725239287877549636036271447519894266176742068672886872850506006320921165954 (-2261396513182330992903/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p32_3_5 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 1430037066463291675827402751478611470757042787529388286619282379956276918567978626337287262154572501584004917761558560007587304524953686803063796506699804329931625936721241770282186020977737687776164839338463926126471767479709484674389831721742466 (-280555547434213736403/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p32_3 : ChartTree 26 6 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_3_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p32_3_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p32_3_2))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p32_3_3)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p32_3_4)))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p32_3_5)

private theorem support_Hlawka330_advB3Span2Cap64p32_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p32_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p32_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p32_3_0.Valid model_Hlawka330_advB3Span2Cap64p32_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p32_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_3_1_valid : leaf_Hlawka330_advB3Span2Cap64p32_3_1.Valid model_Hlawka330_advB3Span2Cap64p32_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p32_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_3_2_valid : leaf_Hlawka330_advB3Span2Cap64p32_3_2.Valid model_Hlawka330_advB3Span2Cap64p32_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p32_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_3_3_valid : leaf_Hlawka330_advB3Span2Cap64p32_3_3.Valid model_Hlawka330_advB3Span2Cap64p32_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p32_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_3_4_valid : leaf_Hlawka330_advB3Span2Cap64p32_3_4.Valid model_Hlawka330_advB3Span2Cap64p32_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p32_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p32_3_5_valid : leaf_Hlawka330_advB3Span2Cap64p32_3_5.Valid model_Hlawka330_advB3Span2Cap64p32_3 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p32_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p32_3_5 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p32_3 : tree_Hlawka330_advB3Span2Cap64p32_3.Valid model_Hlawka330_advB3Span2Cap64p32_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p32_3_0_valid,leaf_Hlawka330_advB3Span2Cap64p32_3_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p32_3_2_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p32_3_3_valid,leaf_Hlawka330_advB3Span2Cap64p32_3_4_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p32_3_5_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p32_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p32_3.orders model_Hlawka330_advB3Span2Cap64p32_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p32_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p32_3.orders model_Hlawka330_advB3Span2Cap64p32_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p32_3.orders model_Hlawka330_advB3Span2Cap64p32_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p32_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_1_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p32_0_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p32_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p32_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p32_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p32_3.signs i (model_Hlawka330_advB3Span2Cap64p32_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p32_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p32_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p32_3 valid_Hlawka330_advB3Span2Cap64p32_3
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
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p32_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p32_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p32_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p32_3 p ha hb X h

#print axioms solution
