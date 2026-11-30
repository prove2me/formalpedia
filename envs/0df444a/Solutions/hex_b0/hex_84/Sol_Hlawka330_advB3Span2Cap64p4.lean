-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:27:24.503706+00:00
-- url     : https://prove2.me/submissions/f58458d8-7f0e-40dc-9b76-6928e4be11c2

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
private def cap_Hlawka330_advB3Span2Cap64p4_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p4_0_0_valid : cap_Hlawka330_advB3Span2Cap64p4_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p4_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p4_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p4_0_1_valid : cap_Hlawka330_advB3Span2Cap64p4_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p4_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p4_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p4_0_2_valid : cap_Hlawka330_advB3Span2Cap64p4_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p4_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p4_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p4_0_3_valid : cap_Hlawka330_advB3Span2Cap64p4_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p4_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p4_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p4_0_4_valid : cap_Hlawka330_advB3Span2Cap64p4_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p4_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p4_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p4_0_5_valid : cap_Hlawka330_advB3Span2Cap64p4_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p4_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p4_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p4_0_6_valid : cap_Hlawka330_advB3Span2Cap64p4_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p4_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p4_0 : ChartReplay 64 103 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 180238782274836544998675708101490720283276857386708728453215560166522438889496577062473435245503969195061860710300196365768023171423534378487385902064887687593293495860714385452842421651640840395078090479069019341274821941555087417808582459983728518458696113935117203958568517448831841890005052619051087673629120806522903314629198119376532427160196985986986444996435561753527143904193607341896561194333134203506941313364471002255035175507230589273131087832250218376192603420721750883771691358941713430342908105774792652311855124084008271269823373120949546334834037037681360236468173480233659625954589029407329193750549718900929540290450268387371468005332266537138258014496099215900087046485752877970886886342841451591191307016674625819451451302083733938573490184839210123450742792564342282965248038955091470451978551485824992747228252544402620384280609567689345380529580407691664841353690604489570869770297729594196598331497546709431119440555492653382637896662041306103357304591928847561427658788064741838394512958402727421111471209597180174927442125801176666422791182560123121967335181095283995242940104439759356235061899779759641240760808944908976787551051087334492345962757599096652181076344358157206333465798140979946273160981869663958322718279168257647324141577836598918840929844937593698397463207175720531134412543355393158253781228317413634168953496462146517572972937639418155993481778304574204799625273398756662503285422858095732846919926042732836619718946996764785461265462994689861300525982580661587650778089393882405826879309376019672926002457920640600094270249090204004913126365831696321391629557014771799224312733686597918138016198379960835007058385077882845543066438848979281580674629129819180036790046265671371692505189664859278656067537447354829364026861863927484112269796834888126592518232122188586756617526607130530447025826916173835242860243395128775009304373124084782814576104647136443766633057841497854676277173241233764485653042606255546855018648078007001862634021262097623382771955306182162189440661461344666140638391939513386077402387571228313058019380224001248339634871771836489415995624815808827930541270022285146454213096830144079410437942437047222174087661227187166809692314658845343546463868989378497304154734594243729800673606567309364998950022015036754897501766855505013876207279724880641420884684187444214236905290354121510882674905506710450279926403734510410834526635956325288547167056978666605434834475713661201624817567608117993298979832392249521992055250451554465897666160414881414678016805451864790286406041097686713362334865358072784768419639951053167372708140589622769140965762706917368932447896159923479717605027321469582118959 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p4_0_0,cap_Hlawka330_advB3Span2Cap64p4_0_1,cap_Hlawka330_advB3Span2Cap64p4_0_2,cap_Hlawka330_advB3Span2Cap64p4_0_3,cap_Hlawka330_advB3Span2Cap64p4_0_4,cap_Hlawka330_advB3Span2Cap64p4_0_5,cap_Hlawka330_advB3Span2Cap64p4_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p4_0_0 : ReplayLeaf 103 7 := (decodeReplayLeaf 11 71949950872899743925646916882342773002453656788676316589484234550433631012983301940400449828951843147701439737231124386603477525888654773693541230279403841797625970944 (-110087278583520726477/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_1 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 1783872152759226488268626598887601160417491705507202572060413204060790526672077241082278750567093330939600521580113831732024623161746217801219200367693107633932393824112613574212791852343685125602736538872446507818965036315789141814951491557884162 (-226318517310640666947/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_2 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 2291954588032058799260269889265929277511791840896522507795058976143499079654283944818457396815201197414164343257274337964850575702403372730918350802853203706565051364207517225284901620895744649337404570911688060846994181426954949898037417946874114 (-436443522245218731/97656250000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_3 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 1735698561550258391777622584706427165082530709898114692394411899177069998722026412288081849248561936566061410296077954541464153360292127913143957210625501667620747330878910868533930329924945844483898829994803546005082318239203647932490485993537792 (-226337437365321785859/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_4 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 1927349251892728379496670630494098729633274103708673247374433989781156700695520012415171852765900493095035441625756936602048228321815434576549783001145013003663884707924200109873084888551251722057838011879020464547774664054112137494753428683186306 (-2233918581949978839/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_5 : ReplayLeaf 103 7 := (decodeReplayLeaf 12 891334588273556663350824514556157174466683098523893692531451973007024874943108543678538201083337525886984649734681243383877764250664753881695717890690468438260232979465026107118174338 (-1118323776255938880981/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_6 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 467562813708792696362287850263228949205908125127006880475147019024981056522148748599143334082104781026274009297626313322049277307641408598246787529784258105458286208474374627843336815100294318931642871718038437720149007181202776572784936750616705 (-563574883038748613529/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_7 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 2474679177319658017296538550786861151405043435249098291937529168031848204370818028055950268651644443404796823301633765239055049756332114552195354652713370417133680326921963267660103938326832914074122946804199787761492460406107851326280775343505670 (-558704040670243308189/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_8 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 2092489479665950536175544208188919744213628727927307620605072763289132808805816646697356661930352573152658075817548972254186276877475553802270525986011801656957840382333423988996806171765907711307111663667434606240456017012277870354438714068795654 (-2169966388058525763/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_9 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 1139302729139198092063821705232322074909726038786426948559572322604040636386380092310809190837840879742593873807650805476661506843548947368803720803435494606361091574646668404018927904455111339146787131736750292925361417130585492361737577959903494 (-1130344575895756450539/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_10 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 1035985466025186299044603272528960731962876821930487876103517125532193368124558489316609062052380976531094419522601621107878547679983685938084668354235704975245629592466332438148904118747608796481159255146157496093030484717799174154096019593777414 (-1048167305201697280719/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_11 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 1951424899410582204555966116315822122469476606673962023890106866436029193255883654854528149246406841401479535926602589853802563882343904909044232627366832855068418346932446023739368629444370731263340165528289026529148934328179209494567535403565318 (-1115783335188188517/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_12 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 1318270309044771127546167785995211914607715348046624897369947452804697150037467075367335774651520046215912992536064511474066360853826591712749565640276778571439557274121410507577036636454912667556832146666621993655058798044441490253305890595070081 (-1089275767155622959/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_13 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 472166686970725561593225991899553461002301593382486480923190302251225928732573286418403481519088920527718828579746462086480527526076776351163201053206079881387850143195480436364450433733160309542159121136740703269440750336818365112144254990000387 (-225536075923238438061/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_14 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 2798360147909678960884386916129816231333138796332839189270787696159989950171651829270074995338510737870795337240868480567979575671592319843703519613844228842508885052256932976005200933823168560363669994888441312658653446985287650456137210243932290 (-2233435406346174213/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_15 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 2052505903231098510804771027082115407506348871514249130976782104302260150194483745150716894160185429619051814402580270718548869574280643605085125757082376346773442787490794245038558740326562579429849923916495439283573829330787907110385856376635520 (-2166800735319968211/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_16 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 1276143252485993643553896798551455822974527426773455961155195185504778821949078158051963899403872610567576934365253011262648987652253877613986285263454727619384272492142672048176121121601410927327467079975836125480967231557121509135036796172607746 (-2260574525234161626207/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_17 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 966101288667526967188576222100698540434822003390439393093761479325554055347037828570820034156075170163351874873960517060814794330826020254995706637771563495776932076703443121504298593045144200675699203810099739028463123745522163981559316675375234 (-523852830712556326839/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_18 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 1960596258371312147598795531079703347790024401543078311554204669054769999069035547978939181521369488587108225660299627793418638189637009759448453478162663983232211849322788796329393871938254931703768618891803194284069022231436038348523058791145602 (-2232738190286362239/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_19 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 1199384586670417420627585940765539582460742182995140628885628518149613238948387510596169108480553084337229494456622924255516187580812697744963626043132034536338286977867146065305299061237950544890000371543085381559503426072144601721450504389173378 (-217903833130449822807/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_20 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 819048050043490534779033256674646452551329347623456636744424160394325633004344722635101180718709014600565967679452771259760621566767386294152080212279482405435728988467833918180638051594282013262658438023977734495932890439311611780525201348854020 (-110465199722877756549/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_21 : ReplayLeaf 103 7 := (decodeReplayLeaf 16 1197659055607389717812456137835226156141055271979154125021099105649559970837120045871319550721765321948034999596904268935344207812917835779741283108575407757249857269437325907436355028681610410753594987036683391614284129799732673301078021363581058 (-1083375676853136812919/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_0_22 : ReplayLeaf 103 7 := (decodeReplayLeaf 12 11464489575400524852606513103650666752720176672903964187096041413888185127160548476731380026846071007658286973847360015590769045154713992948219658409224104936808618749279212762167959681 (-273565484898632047557/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p4_0 : ChartTree 103 7 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_0)
          (.split 2 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_1)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_2)))
        (.split 0 false
          (.split 2 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_3)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_4))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_5)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_6)
        (.split 2 false
          (.split 1 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_7)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_8))
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_9)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_10)))
          (.split 2 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_11)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_12)))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_13)
        (.split 2 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_14)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_15))
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_16)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_17)))
          (.split 2 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_18)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_19))))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_20)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_21)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_0_22))))

private theorem support_Hlawka330_advB3Span2Cap64p4_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p4_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_0.Valid model_Hlawka330_advB3Span2Cap64p4_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p4_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_1.Valid model_Hlawka330_advB3Span2Cap64p4_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p4_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_2.Valid model_Hlawka330_advB3Span2Cap64p4_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p4_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_3.Valid model_Hlawka330_advB3Span2Cap64p4_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p4_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_4.Valid model_Hlawka330_advB3Span2Cap64p4_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p4_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_5.Valid model_Hlawka330_advB3Span2Cap64p4_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p4_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_6.Valid model_Hlawka330_advB3Span2Cap64p4_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p4_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_7.Valid model_Hlawka330_advB3Span2Cap64p4_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p4_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_8.Valid model_Hlawka330_advB3Span2Cap64p4_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p4_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_9.Valid model_Hlawka330_advB3Span2Cap64p4_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p4_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_10.Valid model_Hlawka330_advB3Span2Cap64p4_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p4_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_11.Valid model_Hlawka330_advB3Span2Cap64p4_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p4_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_12.Valid model_Hlawka330_advB3Span2Cap64p4_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p4_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_13.Valid model_Hlawka330_advB3Span2Cap64p4_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p4_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_14_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_14.Valid model_Hlawka330_advB3Span2Cap64p4_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p4_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_15_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_15.Valid model_Hlawka330_advB3Span2Cap64p4_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p4_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_16_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_16.Valid model_Hlawka330_advB3Span2Cap64p4_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p4_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_17_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_17.Valid model_Hlawka330_advB3Span2Cap64p4_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p4_0_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_18_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_18.Valid model_Hlawka330_advB3Span2Cap64p4_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p4_0_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_19_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_19.Valid model_Hlawka330_advB3Span2Cap64p4_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p4_0_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_20_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_20.Valid model_Hlawka330_advB3Span2Cap64p4_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p4_0_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_21_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_21.Valid model_Hlawka330_advB3Span2Cap64p4_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p4_0_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_0_22_valid : leaf_Hlawka330_advB3Span2Cap64p4_0_22.Valid model_Hlawka330_advB3Span2Cap64p4_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p4_0_22 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p4_0 : tree_Hlawka330_advB3Span2Cap64p4_0.Valid model_Hlawka330_advB3Span2Cap64p4_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p4_0_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p4_0_1_valid,leaf_Hlawka330_advB3Span2Cap64p4_0_2_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p4_0_3_valid,leaf_Hlawka330_advB3Span2Cap64p4_0_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p4_0_5_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p4_0_6_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p4_0_7_valid,leaf_Hlawka330_advB3Span2Cap64p4_0_8_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p4_0_9_valid,leaf_Hlawka330_advB3Span2Cap64p4_0_10_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p4_0_11_valid,leaf_Hlawka330_advB3Span2Cap64p4_0_12_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p4_0_13_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p4_0_14_valid,leaf_Hlawka330_advB3Span2Cap64p4_0_15_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p4_0_16_valid,leaf_Hlawka330_advB3Span2Cap64p4_0_17_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p4_0_18_valid,leaf_Hlawka330_advB3Span2Cap64p4_0_19_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p4_0_20_valid,⟨leaf_Hlawka330_advB3Span2Cap64p4_0_21_valid,leaf_Hlawka330_advB3Span2Cap64p4_0_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p4_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p4_0.orders model_Hlawka330_advB3Span2Cap64p4_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p4_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p4_0.orders model_Hlawka330_advB3Span2Cap64p4_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p4_0.orders model_Hlawka330_advB3Span2Cap64p4_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p4_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p4_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p4_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p4_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p4_0.signs i (model_Hlawka330_advB3Span2Cap64p4_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p4_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p4_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p4_0 valid_Hlawka330_advB3Span2Cap64p4_0
private def cap_Hlawka330_advB3Span2Cap64p4_1_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p4_1_6_valid : cap_Hlawka330_advB3Span2Cap64p4_1_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p4_1_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p4_1_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p4_1_7_valid : cap_Hlawka330_advB3Span2Cap64p4_1_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p4_1_7) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p4_1 : ChartReplay 64 70 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 861940985293327209377416776451091622450411571242830667170055335507575204677369556781874009962224467704181972013759358954470750290424198511697985585253881236228376026651842958355909322231774539555987159867666122895324194513268014920814900589829788918423418806573192629600660648986555867502722592724019523764047813887426956727663921914369967208204400676628875155303453095307559101743572445916302595744368376242069015522756440189485887115470866501195029898062321966932311668265103091575882792366611269517921317093317101003691060897722573940139797669818105585647534617198191323926664070234708966374397680310334041638106156934719391889745497393467271663909203059238317287555844324303304786386367788581393836053881126333090591005287397525208349816445209006783180657912184346865290934810747775580102029319968301327756851618461093185866454375510651491743213321476997837063431849142839520698378101122659561201143443373729685185580974538294780935095890945918004050154446735962102684025826064499456385234311319492798324396634732061309151918656746277995802134152438640608683458500394008660547185736603460715671142429433241596667138970930142852124224290880673467989753641234611614271466652706954433529903337724698629226695899363847497900901606358129247823540239108095298880246939754345316061669943281841888563609652905689070375653843986012867544129157393310548733631812979556128033973040624166569949392287620622881055651630013287217385983924894496514113282438020176182699470652014774650835869985160215036483284037057755018167244151593387642445980096535059197517444980116926181253554643585902567557777055412747247627152089813677597258668368837364609151310745723039251292386947950761827708932744797754436656510563972933184839632684225439799012880790183465119076655267769367169038348815788675770109908485778796915287828497348286 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p4_0_0,cap_Hlawka330_advB3Span2Cap64p4_0_2,cap_Hlawka330_advB3Span2Cap64p4_0_5,cap_Hlawka330_advB3Span2Cap64p4_0_3,cap_Hlawka330_advB3Span2Cap64p4_0_6,cap_Hlawka330_advB3Span2Cap64p4_0_1,cap_Hlawka330_advB3Span2Cap64p4_1_6,cap_Hlawka330_advB3Span2Cap64p4_1_7,cap_Hlawka330_advB3Span2Cap64p4_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p4_1_0 : ReplayLeaf 70 9 := (decodeReplayLeaf 11 1778960355568855865226312168833251458209574684208743120798284580704188139231534929096344303096675535222248236616852162317758325555981382093092626569166034495394729132288 (-549360548867640569103/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_1_1 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 1685691813357807713585347571230483587510654390998788441716136430086963827381981362722221987270587724001787472366466025386121811950694894279732904000175868862351651386820336576198431601961929663390805129622162164810791743996717327817975462522302594 (-1131733097926770529011/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_1_2 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 1672754172307481249631142512196277253553535907204851140491033238698247419181883039845482679154316925422545377448625664407516025423722645280921742886149960821364106368114173293277083889360666072161631416304517602562213112746227649815478602723983616 (-1131622808774298515283/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_1_3 : ReplayLeaf 70 9 := (decodeReplayLeaf 12 7848416595064111781432891494533735050471294461860657566437961774890479188321440361795286301515119660583786318691979325630998237256392811722393940493352107733355744807576700696134017154 (-1128007402454006023173/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_1_4 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 216795356736537603744415043220029764212567718889519689448998504263214252608376740819322862229941946655506586438146188348759396099494320697935414968805789702879717604878668422452263073342213231207308921618584969730457870723874129798639736993816705 (-225472086598218014433/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_1_5 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 2439068542053137568258974206569592810043421313153107529574369291727487588123483571997846717641016539376940902129531907843730110400716499265293241438958646160358460581158395092353088601825586182212595504919177286288185083647329745574248676760453380 (-11228626832460633/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_1_6 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 597770512027000167505941645115662531063393370857860447268397869349090963367191072339048589475331951439536558009903073947009849776675236062399073566708534488268782269801658420211211737143177788835555918705872626526903954302445986457708309629174020 (-452390806132107108723/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_1_7 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 926571970715913990537300270954204054913922418399107460172682555704088763752885845236914367308103591096378171864937520727727376266839674850977442585316939969612174846442398556819409155064382944518429586031145986871497353102757441245111149346652420 (-1101084080611278993639/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_1_8 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 258700519486902472697381724973741603422755567334042270334922896793369821541161545576258895642456629566657827098249654591650956079093357521571807956524187414996810262529116319515298527244501316016435864493778837068171693967467501068989879557677315 (-1127487409746947798559/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_1_9 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 2083675771119977541196388460535073433866461819196173008088120244587051968889342943486892414319384262097863835623733570279767501511307639043772124328086290029332218546217220538676862129347155989770325742004776859195282973671172069598920934463340800 (-14039639342249288751/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_1_10 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 596517576486903800619589349213272942919827667610716729143041898852364933249532088568567375009142472198309965731315278332899098018347541459991213948973563104770817743748916210669743115426642008517975197229101298583625300220252942167683369797357825 (-11309772944063937843/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_1_11 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 807571146951798590388865892554158314763971443343054960913448067197361257186392518696526495026872383385676104162392681315207450948353077500959899146702793261007473800135498588119536725273406335027504549401323149604810267281402979996191970362822785 (-1100100357049416292533/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_1_12 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 435106045081298425308326732185056429390600045268693597596104109002480400883336994211108450627035490166675511482467527021591854618482164974461405629726061095895408218844612815242050390272072435941396322451665335676397671153340095319386384923398408 (-1106270722380309656349/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_1_13 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 529063187122881038092007517264037066700542083832868217067933200197139435691955952174725736198076233084139699346324704492102859777697286258387370490259530167296888367392356445747186961786957344603894933623460877527908917958175669391794114865979522 (-271603068757498530597/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_1_14 : ReplayLeaf 70 9 := (decodeReplayLeaf 11 242180863516399778493849756674859558338055247939862364328820946090768697834672356488965034332102057549994328655033382298304779779283646584505050173356424514354138808580 (-220462590023767435263/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p4_1 : ChartTree 70 9 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_1_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_1_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_1_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_1_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p4_1_4)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_1_5)
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p4_1_6)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p4_1_7)))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p4_1_8)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_1_9)
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p4_1_10)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p4_1_11))))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p4_1_12)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_1_13)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_1_14))))

private theorem support_Hlawka330_advB3Span2Cap64p4_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p4_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p4_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p4_1_0.Valid model_Hlawka330_advB3Span2Cap64p4_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p4_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p4_1_1.Valid model_Hlawka330_advB3Span2Cap64p4_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p4_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p4_1_2.Valid model_Hlawka330_advB3Span2Cap64p4_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p4_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p4_1_3.Valid model_Hlawka330_advB3Span2Cap64p4_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p4_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p4_1_4.Valid model_Hlawka330_advB3Span2Cap64p4_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p4_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p4_1_5.Valid model_Hlawka330_advB3Span2Cap64p4_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p4_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p4_1_6.Valid model_Hlawka330_advB3Span2Cap64p4_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p4_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p4_1_7.Valid model_Hlawka330_advB3Span2Cap64p4_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p4_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_1_8_valid : leaf_Hlawka330_advB3Span2Cap64p4_1_8.Valid model_Hlawka330_advB3Span2Cap64p4_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p4_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_1_9_valid : leaf_Hlawka330_advB3Span2Cap64p4_1_9.Valid model_Hlawka330_advB3Span2Cap64p4_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p4_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_1_10_valid : leaf_Hlawka330_advB3Span2Cap64p4_1_10.Valid model_Hlawka330_advB3Span2Cap64p4_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p4_1_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_1_11_valid : leaf_Hlawka330_advB3Span2Cap64p4_1_11.Valid model_Hlawka330_advB3Span2Cap64p4_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p4_1_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_1_12_valid : leaf_Hlawka330_advB3Span2Cap64p4_1_12.Valid model_Hlawka330_advB3Span2Cap64p4_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p4_1_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_1_13_valid : leaf_Hlawka330_advB3Span2Cap64p4_1_13.Valid model_Hlawka330_advB3Span2Cap64p4_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p4_1_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_1_14_valid : leaf_Hlawka330_advB3Span2Cap64p4_1_14.Valid model_Hlawka330_advB3Span2Cap64p4_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p4_1_14 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p4_1 : tree_Hlawka330_advB3Span2Cap64p4_1.Valid model_Hlawka330_advB3Span2Cap64p4_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p4_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p4_1_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p4_1_2_valid,leaf_Hlawka330_advB3Span2Cap64p4_1_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p4_1_4_valid,⟨leaf_Hlawka330_advB3Span2Cap64p4_1_5_valid,⟨leaf_Hlawka330_advB3Span2Cap64p4_1_6_valid,leaf_Hlawka330_advB3Span2Cap64p4_1_7_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p4_1_8_valid,⟨leaf_Hlawka330_advB3Span2Cap64p4_1_9_valid,⟨leaf_Hlawka330_advB3Span2Cap64p4_1_10_valid,leaf_Hlawka330_advB3Span2Cap64p4_1_11_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p4_1_12_valid,⟨leaf_Hlawka330_advB3Span2Cap64p4_1_13_valid,leaf_Hlawka330_advB3Span2Cap64p4_1_14_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p4_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p4_1.orders model_Hlawka330_advB3Span2Cap64p4_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p4_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p4_1.orders model_Hlawka330_advB3Span2Cap64p4_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p4_1.orders model_Hlawka330_advB3Span2Cap64p4_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p4_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_1_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_1_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p4_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p4_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p4_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p4_1.signs i (model_Hlawka330_advB3Span2Cap64p4_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p4_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p4_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p4_1 valid_Hlawka330_advB3Span2Cap64p4_1
private def cap_Hlawka330_advB3Span2Cap64p4_2_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3641922310739/5000000000000:ℚ),(26596373/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p4_2_6_valid : cap_Hlawka330_advB3Span2Cap64p4_2_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p4_2_6) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1853238709889/5000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1853238709889/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p4_2_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2911807585739/5000000000000:ℚ),(4882503/10000000:ℚ),(2098269/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p4_2_7_valid : cap_Hlawka330_advB3Span2Cap64p4_2_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p4_2_7) (p:=(69/20:ℚ)) (caps:=![⟨(1853238709889/5000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1853238709889/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p4_2 : ChartReplay 64 81 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 395179716283240717006463799343149211849688575161881438530296279795901978230651505439151855508967506723346719201257923432488275531019166665855630808893421797425094334990752677827428764169784291917614442562685352153005048038135230613781263282924449482432391599791638051810328652417567243057600437908645212018265818358886398279440469671575076722317996005066440423719114083124491722972185643237006216235189733734100668548573117469069322493815678305483579641640625952068952560510523057489101744799276402514370039793287472118595910537629834775024112781134480139934034542043140549284869156570109742125102721091938130735475485030929703495029449003484472867858711233007348863837134383575762461105394699176428950316905781152633031523791141406133046186686703647776750112687303277134895164200791245236319261115462345245298107191660000418019947413849435355918971880195693253523906453940973786114341027628580626303142746465255886795720384190962473420108241566690656400439647048788038501004235092300193763125201591397776200952419629776564137524426144087410794219945833106144178025728985708511108090911289208146446644505869336266051815970729586477160661378764783652611648760173951341641139776326706412816323416644841396551066359091900514513539129670760969252254619582125156570181081533457902630801414897959966537780352951442153262012286065439099631650820927269727987441696190438342892248283535967952380114585887609836683238528089413065458434333281795090166636284061208284761367808167150050771061654742606746346430190427089609958342483164133494745160282472765905270821578630798221868676996677749427701179801540615515936740800106951075186584756330549037084745259225432072922438034204229416617525013175079968393096447645332416760315560984140225976637816765073186159503936515111033854201930116940708724003969517563474427941412261204199098397524264168518516160579525381452300032528892060943411302347523427833942684152422463053518080701941917766584086248084538345660339145857818030018938822305985101054832857409353411603232013218720423793746498552274653849490127826152772881214255964742879347427720979243218949868339307 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p4_0_0,cap_Hlawka330_advB3Span2Cap64p4_0_2,cap_Hlawka330_advB3Span2Cap64p4_0_5,cap_Hlawka330_advB3Span2Cap64p4_0_3,cap_Hlawka330_advB3Span2Cap64p4_0_6,cap_Hlawka330_advB3Span2Cap64p4_1_7,cap_Hlawka330_advB3Span2Cap64p4_2_6,cap_Hlawka330_advB3Span2Cap64p4_2_7,cap_Hlawka330_advB3Span2Cap64p4_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p4_2_0 : ReplayLeaf 81 9 := (decodeReplayLeaf 11 773282219997248987097404734175471229397726883643008049576112982670367323439939908498626278164138790821368850978900814962155882943355502701611900246791150973617406181632 (-1104640641902761030311/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_1 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3327337509675088033026821388168144381391343339447704826438945835970900446300368523028196857418882259832365066046801545744752049369161949267218701955655612166346375588136253262655099880664240279309360321393037696582427693368161235165189732534550784 (-1114868990269551319797/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_2 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3158955975714201517840253975203101931379795063000806130881790592985343638864275640411163544184228784789329286049704323715690655868166685404569954391137638466410910635309320082550748639740183954782710568669500569014781879069864462515134949900648705 (-557082664057988628333/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_3 : ReplayLeaf 81 9 := (decodeReplayLeaf 11 759358911352151904489679348482007842623692107554549125182352679521130677067969999535739062790871937873395138603940354195728803262841633587125001674360565839240010629377 (-140528949160177409163/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_4 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 9920391284959726633598071656632986000276582307680178354752832474351128556562348331577593243213294954107669284122888612523838116765395936694094809543703045145943212584409294139800487064693361741665015026803133642646479426371958992011919037259905 (-1131723992165471354691/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_5 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2573631443579408345038541240866041011596923779162749799227115591496765325444984328310276499320681472275522558852350981416206765609420092835691967433109255602117089544381546055050126398799059721502228368196711995146047199630642697477421779802620164 (-562891057525638702981/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_6 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2608764352077517352432942556941853102956786284400888475399114676785588921128000104853739747947139233663153808134819255731123933328580664299874102322013570757403580326752582323126110664025451983760839604807981193074706511447787597352084291291300100 (-137976011086496270823/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_7 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 616406883052820822109419058282907010200454657018821191251122921954913866793263823427158219043807987603127527433181044199657694936771347726223218974917676626304153855544891400368098750974411013436180539073718907014751318486535844087871852503531780 (-893479539466960533/200000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_8 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 475082484656952966385951649132618530316604954544361875906747304483298866453638491840326791294250109687642511775644462196365317277660700672631261467010809486630757205400193973872246401486906363717028414796927033855573151939495408655698921620967686 (-2235972702340253480907/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_9 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 495176676385093467169549461292868919778135383626968380077168549799159459077762678920562615394599264621977077295923367140098157161833305628846099667678258936893729740243777224425924800024101248187235034695300711517884890607363167529426436218232961 (-360079978189683981/80000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_10 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 1944809994670782839275620436215710542452904078437643026206518323441425207714555537921321328692543134658843153421733893597769787644314188558813857525154933296081391444000835261461519875093884808468264074706732454949857712882086036012337223705587972 (-34970463935771527893/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_11 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 620468276874934979876620977441218102369681153024491448352034011275292101571910740500727423523984432326146805255288351694792719978884353039845467481149614385612435749091012755230812298930200396715967161309388034014661401332918288062303204332118276 (-564030192977471853903/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_12 : ReplayLeaf 81 9 := (decodeReplayLeaf 15 86944042156147814428051641539017890428331440423287054537500096752100010253994489949212527411354681033819544922819066877461389386358578922535889092339737905998700496828227490707773627848733915794000038239544317277227792727565152515 (-5658664981853367579/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_13 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2026053707647344032018220360433751616537831893846419344783631253329376534578673666068270891295815321193468118891220534521148453608564104892159476841844679305884136420220152639803114135541286523984253817749070856575796476207173817484665366762696960 (-562838384322514386813/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_14 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 2621327047550650834359478728470541490737084681407704233057304819675329670978020147526379740641139069144146884278640342892729544777890499191877962367130883000863398503994309659409732864518652135440152762661352626037205889901659151219777132708200704 (-551714945526166967199/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_15 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 700097522903867951917134616314562866719109498827414541056295148711052147101530887819522475854891824229372663830951465145004250224500118296965616137951069903316433421537350738043055424162477321062518328118053665482563970611373932527434764857082112 (-223298878708152782901/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_16 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 430623784941971785951766957235579918341301938250670298590961367589099727832145105823522118112515814542218128708898933476219435394901155993339903340159326514001852181279884546470649940187440924287864075088618615418658421271091638055935154204442881 (-447231144115157737329/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_17 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 615114173848509282578043344830264478044699770221234298287521273283058216120000387865047031342365395204005450461815336816311216581725723519376681432292350793697946248161827019078209438216310624355223870308049204938622984661531485178842015083700481 (-1125216954189094529013/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_18 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 1043003915872832007837204091466189937499985031856952180765969490539236918155456411895859992521236150014232702065063608726197156680643068044072249647081931425155407958568453010732500231554472222946255107124633503479596793004931544536600943833088257 (-70013096436527066157/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_19 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 621153545592570277240096717101743927411165179890895030380795954384910764911001556791758907105010226737924766828737930608518478141299745467713592987491032545449020910312305957070236218667832278435836755538498758389516715301079235842563731866222849 (-564027229242517628907/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_20 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 164829749069771355257370406771476811534690641894233704450402409349332279526029055194590836583631858005853686635461555813092582872271401446193678484094023348263119190935272066336062902319413487014813624510922758488392250484193939027470219229155458 (-1123525675119026878221/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_21 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 151318919247530834572107991428130122253231579897860815594035014680369802379150806608680839295481848246003051552859265288594185563834066519399421207784817486216181259963429078199055914843438011377773133198649997500986492053789339798605878543069444 (-553766779600831384863/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p4_2_22 : ReplayLeaf 81 9 := (decodeReplayLeaf 11 1351002123073575472096285048526095935961699174007668810578068799210747855176888221689897639026565867603809105505034172001040840254077548285172483446682764820142076428548 (-1119709862356446512271/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p4_2 : ChartTree 81 9 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_1))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_4)
        (.split 1 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_5)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_6))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_7))
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_8)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_9))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_10))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_11)))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_12)
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_13)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_14))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_15))
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_16)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_17))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_18))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_19))))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_20)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_21)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p4_2_22))))

private theorem support_Hlawka330_advB3Span2Cap64p4_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p4_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_0.Valid model_Hlawka330_advB3Span2Cap64p4_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p4_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_1.Valid model_Hlawka330_advB3Span2Cap64p4_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p4_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_2.Valid model_Hlawka330_advB3Span2Cap64p4_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p4_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_3.Valid model_Hlawka330_advB3Span2Cap64p4_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p4_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_4.Valid model_Hlawka330_advB3Span2Cap64p4_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p4_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_5_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_5.Valid model_Hlawka330_advB3Span2Cap64p4_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p4_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_6_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_6.Valid model_Hlawka330_advB3Span2Cap64p4_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p4_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_7_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_7.Valid model_Hlawka330_advB3Span2Cap64p4_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p4_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_8_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_8.Valid model_Hlawka330_advB3Span2Cap64p4_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p4_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_9_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_9.Valid model_Hlawka330_advB3Span2Cap64p4_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p4_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_10_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_10.Valid model_Hlawka330_advB3Span2Cap64p4_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p4_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_11_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_11.Valid model_Hlawka330_advB3Span2Cap64p4_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p4_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_12_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_12.Valid model_Hlawka330_advB3Span2Cap64p4_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p4_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_13_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_13.Valid model_Hlawka330_advB3Span2Cap64p4_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p4_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_14_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_14.Valid model_Hlawka330_advB3Span2Cap64p4_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p4_2_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_15_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_15.Valid model_Hlawka330_advB3Span2Cap64p4_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p4_2_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_16_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_16.Valid model_Hlawka330_advB3Span2Cap64p4_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p4_2_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_17_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_17.Valid model_Hlawka330_advB3Span2Cap64p4_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p4_2_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_18_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_18.Valid model_Hlawka330_advB3Span2Cap64p4_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p4_2_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_19_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_19.Valid model_Hlawka330_advB3Span2Cap64p4_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p4_2_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_20_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_20.Valid model_Hlawka330_advB3Span2Cap64p4_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p4_2_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_21_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_21.Valid model_Hlawka330_advB3Span2Cap64p4_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p4_2_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p4_2_22_valid : leaf_Hlawka330_advB3Span2Cap64p4_2_22.Valid model_Hlawka330_advB3Span2Cap64p4_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p4_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p4_2_22 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p4_2 : tree_Hlawka330_advB3Span2Cap64p4_2.Valid model_Hlawka330_advB3Span2Cap64p4_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p4_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p4_2_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p4_2_2_valid,leaf_Hlawka330_advB3Span2Cap64p4_2_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p4_2_4_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p4_2_5_valid,leaf_Hlawka330_advB3Span2Cap64p4_2_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p4_2_7_valid⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p4_2_8_valid,leaf_Hlawka330_advB3Span2Cap64p4_2_9_valid⟩,leaf_Hlawka330_advB3Span2Cap64p4_2_10_valid⟩,leaf_Hlawka330_advB3Span2Cap64p4_2_11_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p4_2_12_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p4_2_13_valid,leaf_Hlawka330_advB3Span2Cap64p4_2_14_valid⟩,leaf_Hlawka330_advB3Span2Cap64p4_2_15_valid⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p4_2_16_valid,leaf_Hlawka330_advB3Span2Cap64p4_2_17_valid⟩,leaf_Hlawka330_advB3Span2Cap64p4_2_18_valid⟩,leaf_Hlawka330_advB3Span2Cap64p4_2_19_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p4_2_20_valid,⟨leaf_Hlawka330_advB3Span2Cap64p4_2_21_valid,leaf_Hlawka330_advB3Span2Cap64p4_2_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p4_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p4_2.orders model_Hlawka330_advB3Span2Cap64p4_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p4_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p4_2.orders model_Hlawka330_advB3Span2Cap64p4_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p4_2.orders model_Hlawka330_advB3Span2Cap64p4_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p4_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_1_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_2_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_2_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p4_0_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p4_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p4_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p4_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p4_2.signs i (model_Hlawka330_advB3Span2Cap64p4_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p4_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p4_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p4_2 valid_Hlawka330_advB3Span2Cap64p4_2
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
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![false,true,true]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p4_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p4_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p4_2 p ha hb X h

#print axioms solution
