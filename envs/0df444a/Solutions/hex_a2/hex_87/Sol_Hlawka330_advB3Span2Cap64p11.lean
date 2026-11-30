-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:07:33.371148+00:00
-- url     : https://prove2.me/submissions/8cfb3e56-e056-47be-9bec-2aa9f25f7eb5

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
private def cap_Hlawka330_advB3Span2Cap64p11_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p11_0_0_valid : cap_Hlawka330_advB3Span2Cap64p11_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p11_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p11_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p11_0_1_valid : cap_Hlawka330_advB3Span2Cap64p11_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p11_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p11_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p11_0_2_valid : cap_Hlawka330_advB3Span2Cap64p11_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p11_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p11_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p11_0_3_valid : cap_Hlawka330_advB3Span2Cap64p11_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p11_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p11_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p11_0_4_valid : cap_Hlawka330_advB3Span2Cap64p11_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p11_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p11_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p11_0_5_valid : cap_Hlawka330_advB3Span2Cap64p11_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p11_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p11_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p11_0_6_valid : cap_Hlawka330_advB3Span2Cap64p11_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p11_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p11_0 : ChartReplay 64 38 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 174051930350208314141111914662965554966954231776465496449525597205697184742227283730233910223978218585910029418965135023551375138645118575749220170613443112675323512885699283629093085205777587582758874460585438526515523774139339409310606098866128849809137285337595423564001123059135844706765406275773621501497668607486228729859831278329676336242270931552177799281987270860804214627599770095262641663753857884728344562751038450430675794474884594654129170293771659840650465085718151694806827918529000071878201838820020258784147202576039435397243941160211832563702450047544387256289411369568257303111444942642982482988524303159369522644106891355575497855366757457101873210182892823012844327415159059511919387590427202999806220810239938812297078174894417043623494476587108133751634741044071148264708720375509417459228569810186510220898810335481802093948623321149246748545883767361607978396290549335708083037382682667313269854891207874406501545343184629772027557788309330779442054505674289 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p11_0_0,cap_Hlawka330_advB3Span2Cap64p11_0_1,cap_Hlawka330_advB3Span2Cap64p11_0_2,cap_Hlawka330_advB3Span2Cap64p11_0_3,cap_Hlawka330_advB3Span2Cap64p11_0_4,cap_Hlawka330_advB3Span2Cap64p11_0_5,cap_Hlawka330_advB3Span2Cap64p11_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p11_0_0 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3266311867632303612549657583300123384490248231010500360435887663564208391433991696698024865854523201400156167042143644344538052140308267361083505137199409778614698982029494861704143906799779837930555274312560403856846018569433962927919054037844224 (-552380208978591921693/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_0_1 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3590262163492777382670707507016293245355049582224555068380357390499766869217026348976658066190883184292186907550658364697890209818725014465532943185123204830184515430515901109895547363222455732065845462547585867561896277493082780059326627047239810 (-1110763974265527716589/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_0_2 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3508107953982950946058635626182487816191730066273439413303162164167005951251304326529059677566236728367461335291225174700699784572334847324792078690075592432877469631065672849585118153471146312632983730499731182032167188217475372034019680905216130 (-441522592786357989/100000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_0_3 : ReplayLeaf 38 7 := (decodeReplayLeaf 15 33516792387375078161449315611278710764717315877213459018136631762070950742197481470197564747855620111162434090710738293836837549844350377568585547717935570828835565255380672917625520905046420362699116182401026118110099533354094850 (-1126501803676246163067/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_0_4 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3801565654264248781009973801733212056536668667530746194149185057834557331179069579463698016285086127665720051642267471034830551178155854565462025311928441819323378894096587844667231060511133894498155953524340871891808393199886252733921376593031298 (-1094629628587059945183/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_0_5 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3626372144480753869946511564676343325495643768323241059511761190300211060299135565725767876018988639350774019298329197252488107837411670773524585763000531653305999830170772847729078398167817110320656182135159650642254071276622463119037155298611330 (-556576863118474538079/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_0_6 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 524947693824293388445442994268655097101729069548805292431656145653208430143701067997919791243520653344618341807599377430956548094221860846681383272814591610870844423796263627220875684706346519327730987279030611037430842166556735806271850276634754 (-554981857400710521567/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_0_7 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2011494801400298141955639282336419959943271744092687371559636573714263215152702711231116955276879475217822106635681381869481674318306169210041883966634045661916254437011776741275100312825707584048431483211857690252991920007549764144939721272828034 (-11014891657141447761/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_0_8 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 655328135391403185646475153512399444460819891392954254097756846127288336363086905387393331291737785293197454899329838773105924124836343686947917210326691851486052954658196856161075343191336992410529524333086259852135327628488303228126134749528194 (-2217619301408821838307/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_0_9 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 1111470046192386717244368479614381207714999809892421441551600446951402734424300527883674556559677212523310665121306551683412196882520658450228271181778932349736566278291530171319172968021175206722726168773940676057812753345731050294912494480871686 (-6912223888533826131/1562500000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p11_0 : ChartTree 38 7 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_0_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_0_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_0_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_0_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p11_0_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p11_0_5)))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p11_0_6)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_0_7)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_0_8)))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p11_0_9))

private theorem support_Hlawka330_advB3Span2Cap64p11_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p11_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p11_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p11_0_0.Valid model_Hlawka330_advB3Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p11_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p11_0_1.Valid model_Hlawka330_advB3Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p11_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p11_0_2.Valid model_Hlawka330_advB3Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p11_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p11_0_3.Valid model_Hlawka330_advB3Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p11_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p11_0_4.Valid model_Hlawka330_advB3Span2Cap64p11_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p11_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p11_0_5.Valid model_Hlawka330_advB3Span2Cap64p11_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p11_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p11_0_6.Valid model_Hlawka330_advB3Span2Cap64p11_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p11_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p11_0_7.Valid model_Hlawka330_advB3Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p11_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p11_0_8.Valid model_Hlawka330_advB3Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p11_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p11_0_9.Valid model_Hlawka330_advB3Span2Cap64p11_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p11_0_9 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p11_0 : tree_Hlawka330_advB3Span2Cap64p11_0.Valid model_Hlawka330_advB3Span2Cap64p11_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p11_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p11_0_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p11_0_2_valid,leaf_Hlawka330_advB3Span2Cap64p11_0_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p11_0_4_valid,leaf_Hlawka330_advB3Span2Cap64p11_0_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p11_0_6_valid,⟨leaf_Hlawka330_advB3Span2Cap64p11_0_7_valid,leaf_Hlawka330_advB3Span2Cap64p11_0_8_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p11_0_9_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p11_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p11_0.orders model_Hlawka330_advB3Span2Cap64p11_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p11_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p11_0.orders model_Hlawka330_advB3Span2Cap64p11_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p11_0.orders model_Hlawka330_advB3Span2Cap64p11_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p11_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p11_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p11_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p11_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p11_0.signs i (model_Hlawka330_advB3Span2Cap64p11_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p11_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p11_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p11_0 valid_Hlawka330_advB3Span2Cap64p11_0
private def model_Hlawka330_advB3Span2Cap64p11_1 : ChartReplay 64 32 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1211025367739592939422153457158211444356428113576631807856533988128108314270570358032850980298298102759363055646868995873861484445765772400846230260224430309612434168898534566356476475437025708356500382018825961576337816281601940906451504422756691899523333514055263210395274981825512790415791893564812467686776670432785189373866966141104267879224732655570842839626872518839928848230090491697912983273967894755468830111307705697619244770076305091396379237939602545268623914053565142839235500780994271605253915378487798162254520531795691386470535890540799193726193674840721506153630632375477237226562299425152948315709947676452537388910783896603162365631409616298725236369243830980780077968016884643402687580628304031438319623126531413777648076783326558103235863270634481501866795801281742972402892940862790029704003889733335763575 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p11_0_0,cap_Hlawka330_advB3Span2Cap64p11_0_1,cap_Hlawka330_advB3Span2Cap64p11_0_2,cap_Hlawka330_advB3Span2Cap64p11_0_4,cap_Hlawka330_advB3Span2Cap64p11_0_3,cap_Hlawka330_advB3Span2Cap64p11_0_5,cap_Hlawka330_advB3Span2Cap64p11_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p11_1_0 : ReplayLeaf 32 7 := (decodeReplayLeaf 15 724683630973790896088694393330879201718966618499526720315877224337876838753756781606275661927354670673696410424677574511519867255588442285904085275635895803990174050669864674098875896190320764687296488089017891370230638084524568832 (-220945806994233393807/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_1_1 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3729663100194073282772296405172756049842102991266577351260535711944937912480695110958611441958075480078543385404901316237557091865735770031191508616293895210274442995330973679788880013099269733562184560768653875874054130342311017691177823229780098 (-561171908816666247/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_1_2 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3517042233774274531848707250227877899854727290211786881752985566114301076427209557098420116336488098977142261673715928024102093109973974438258181219003120743506565306735099655224084584464090541824503586500504057223304691345046121208291974803923074 (-138072091539207279/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_1_3 : ReplayLeaf 32 7 := (decodeReplayLeaf 15 33516792387375209032357890870494266000051524722063217815750044648498744723584666546430215626594015863599688870974306268663388812439038671344189702781679934193315910343332764767644813175768440334713388355212164011083195600674083074 (-563037690771739072071/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_1_4 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 577929001580162547577446920285703391638065056434878004452809161413942114331347731943351864205919497657412908695077797650559686519548385008014183406704061258025014278259564969762934052071951939153306627591039295950156818194246469250151333042708610 (-1109225790505140374409/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_1_5 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 1339517103533339058959359609686169465726608842711049750869935574243357401307855867194436141740682637635632643019564634857754534758114486868942688088363494763296238632559193414235822627681903031165518504762085305491811346104190912330557746175897730 (-564882567991147765101/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_1_6 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3802849273089508815662623030580574919382612543182439777388932481230362566983710017457830748146314671839912471632177074322933719411701340537062150365216401565287360661059244357188188728562113536702123927283021837577284713425234753298835627246325890 (-10949992533018483/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_1_7 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3607865617407854217996698972053675018954566326223930847553158680810729745377580290766535571134474190684887660179112769226120088332236201512547085872871772629447894736103804493115587639993141661445775806337139132195846426999545143259364130622701698 (-222363441952209484431/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_1_8 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 2930968982597008445110385092788346220976845969680949432676127754045175844395044888029234301654988973175531591753757816999909221340408066592957096958251217472090237480414014269944222264252769197926382985752764044759793208689218012323966820056105090 (-547925415533675052171/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p11_1 : ChartTree 32 7 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_1_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_1_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_1_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_1_3)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p11_1_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p11_1_5)))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p11_1_6)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p11_1_7))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p11_1_8))

private theorem support_Hlawka330_advB3Span2Cap64p11_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p11_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p11_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p11_1_0.Valid model_Hlawka330_advB3Span2Cap64p11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p11_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p11_1_1.Valid model_Hlawka330_advB3Span2Cap64p11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p11_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p11_1_2.Valid model_Hlawka330_advB3Span2Cap64p11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p11_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p11_1_3.Valid model_Hlawka330_advB3Span2Cap64p11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p11_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p11_1_4.Valid model_Hlawka330_advB3Span2Cap64p11_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p11_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p11_1_5.Valid model_Hlawka330_advB3Span2Cap64p11_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p11_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p11_1_6.Valid model_Hlawka330_advB3Span2Cap64p11_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p11_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p11_1_7.Valid model_Hlawka330_advB3Span2Cap64p11_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p11_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_1_8_valid : leaf_Hlawka330_advB3Span2Cap64p11_1_8.Valid model_Hlawka330_advB3Span2Cap64p11_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p11_1_8 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p11_1 : tree_Hlawka330_advB3Span2Cap64p11_1.Valid model_Hlawka330_advB3Span2Cap64p11_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p11_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p11_1_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p11_1_2_valid,leaf_Hlawka330_advB3Span2Cap64p11_1_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p11_1_4_valid,leaf_Hlawka330_advB3Span2Cap64p11_1_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p11_1_6_valid,leaf_Hlawka330_advB3Span2Cap64p11_1_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p11_1_8_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p11_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p11_1.orders model_Hlawka330_advB3Span2Cap64p11_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p11_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p11_1.orders model_Hlawka330_advB3Span2Cap64p11_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p11_1.orders model_Hlawka330_advB3Span2Cap64p11_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p11_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p11_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p11_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p11_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p11_1.signs i (model_Hlawka330_advB3Span2Cap64p11_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p11_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p11_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p11_1 valid_Hlawka330_advB3Span2Cap64p11_1
private def cap_Hlawka330_advB3Span2Cap64p11_2_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p11_2_2_valid : cap_Hlawka330_advB3Span2Cap64p11_2_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p11_2_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p11_2_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p11_2_3_valid : cap_Hlawka330_advB3Span2Cap64p11_2_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p11_2_3) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p11_2 : ChartReplay 64 101 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 14437695329381905530387012457847434411301382716966984764128826773691985715081554846541491405692724923109752334262253733960183056191959697048873057624022260668709359191975377029724695342189525696890926610194002901211651523181417222299650004329863038757251510691737720454008685670136047102526301342796546573402200932997080651720531728084714458611346049500082933108622133981284226769197315764872340148012742556373292753356676059668053697247149364197235023265267025268992227195506895706068375427100378418535940058710061180983862409899093918332445802261357921882172637871786463120360127652518638075665796378370793836699136046265623182607058769502755499505272885657844345372170497393121427881495572909519793289765998466639130010242423103744442444963917151331712325094311163904657714403719828309613779426658808017166281549918267569557904555790415771082214491522911083997399543162435998684572799416854065210207384694682176978379610134373481070346381294603508180823118411336760945188527608090900338760974003347102424192258970265316273612974087933059414889430874293060191299406460243348302077544808232032202804122403546164248767605159636847298815378113701498612893975629077388546582311837458957725798027962265303506997341532801828931233676536230901267167231067201216931682327507922165824459910289439620411775712914949580765526902656058726853813106232266910350629680936352232460481777878429193497425540075558488056094174078522706444909753397663665446246618876478713958271120794616952490157328417125008407409426508946136726821280072761810476315482659317330234099144703175994194017163289865072230554163688136396686058071360795726512027675776267910822307519736675622231241832388024860978020882416936358276578584393451775594674327308231713918116785098180497342469038648609393566396601153327445435697723553178389845580024900149682632799429705222130412037612337367311360084501204740300005546062161390470332327363507018491624331502415310520999505102492603540698966874817415768439195377533566318924355855861136983021020721865835479517425131188173590110788303593528332671031937593375846268290757930161548954929576487852064528328868921185482433709026457646750712669615358261925079534605086608586162449542131360034706045532982993555634839718484335991601448191143684826358349809308424202335843630544953380737202939184047900765298549991753099259385308472887385824924980236406122923466813667837791076219531200247063694441291815380079996441679953186043826330340716441869734093133449340686435059434624449753590143738886245461941644921628667472681995190805335660219063407928447626164725890832894882985009463342902329702995078346352326727727949 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p11_0_0,cap_Hlawka330_advB3Span2Cap64p11_0_2,cap_Hlawka330_advB3Span2Cap64p11_2_2,cap_Hlawka330_advB3Span2Cap64p11_2_3,cap_Hlawka330_advB3Span2Cap64p11_0_3,cap_Hlawka330_advB3Span2Cap64p11_0_5,cap_Hlawka330_advB3Span2Cap64p11_0_4,cap_Hlawka330_advB3Span2Cap64p11_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p11_2_0 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 157104437598378118023382326114835948999131973431889512250500432383667466761545408182454862334788651684282789597717339238598121025019690550378677982889347498498692291845154950057029708649643510984866878430479452533944096476230982313745078627115264 (-443293089321819985737/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_1 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 1307940669092573614036109414614841667745563837147954636892594539518207973753026884218601929909266055610152380469767473870234016726590234283660455081848613386975603352189540902950698040966936072200670119392648919805382985016349943116566174001758464 (-1131023864598934629/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_2 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 1168805072481229820209400142725226469114455266078544082445026802581332610335032715887318500454513308070268317361281990205678841608119420969642681641440401333696557766903153201855212066738673852810251360676117066528937973488850434025067538047230208 (-1129276077197004014241/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_3 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 2218467182375231561022654414586801279302580212957450503330470030974053935360076274755308898592348791715788619529545236214541721026457337710678185484138769036099665622291165885203150886726482011467167072377697440395737895487173228609000242687791234 (-1124214595973838305733/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_4 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 145769438188835571691316560872558090549535854894613984544189891719898119580474106883569053436052541866329971902315676665537896091063397519991298647206445830389470650479556335598742350969044354958699794571001224709815730851010833007301392535675137 (-1125128571557145460581/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_5 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 973890258839208408203336289454610650226577225100679613738838077085666269063344453640104183302492291830005807141855523770825199944050325485854221338845599779486522946949421601879117264729254022599071521588219735939828314729969935357942409706537090 (-109127286810026640423/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_6 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 1494316074422968356430641759673087876734183311946610555851510040630473773225422364204451521956543480254470416046366531687059549861678907807933455831716239380482004850048067861728230301513523657112100282614146081285620891936042476233589672744755461 (-1109322990608245220709/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_7 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 397570958336814147578765501863787067142120399839977078782867204681441125160441985499583051212046671748309422653434853013433046559157550267643234965014731146992026527295145160806178071572090817589992656105934513796507186837286024589811975398228097 (-558924443345519937897/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_8 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 943160401762105049676589492465434049142905345638654529066404417096068555579019180147897877883509951968574155417564038429840032641518420751765992142582330695695468820457835530069015673055572704803133153524507883301599199448404720659669728697917701 (-2245427601435136429743/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_9 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 1903505708580387686593689977079248777450858602748650168584620431580041220359384946159332861271019037886487558661945010419361392057731677332592260286628471669070923870757859271518986591580201925238680771893011311021848851206590178974343329323561221 (-138909696447938683821/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_10 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 884949026467034544538933942890850546219538547783838101951168423683216545258175628931466612959314553059922980515026343661217408571343946311864049724796627003096889154210604195987861563716170505289422213853375264785844900957363230226144322834473221 (-565518687617946617979/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_11 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 183327368092139442575130282090616812939170505805894655415997161955052391896148236811970411845386316329940883372313927069280696730011676633906238218620243676104484515755683658644652632735617731260049259574266273746187109354240567618899853746843910 (-112404986195532931737/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_12 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 1588420095110593957472411547921305077785260796382110066215007281576871007637063721441072687241784540771864846073973767093085705567502673804408241829052908917835574188870503017337404499156857787583377320923746618766384456737682555907812131530047751 (-55472462525887926057/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_13 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 1413642580868144215304209124386208877692997973739974019401759533591896729170854554079754139968375542469111933013107173769228678972419644943480080737920960292754639113045803332488435939262798195352455455611146593637349350188297750843611724443959552 (-1126250520429845089893/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_14 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 426492637437625995272848760837104119857215529922668457419730928439523174377692503607921644062382662849984715308715450463941301315206411086703312904675150280513481890138778097687376109171742041136873243412797008743109022785458269633912328424915201 (-564179665182313831839/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_15 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 560003972250287107137744039883378099242444591834301259268896330873099419845598539788324240220855617181958248034612986820346877649920651481274683372231933875699191776574522638841540233502946923376855501412790900441435100474732625309690244241318150 (-445736574275184837711/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_16 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 2041398111203969943905751381580271983623913016089937971192057831297307335267167411653778786540428743889304621422998615615085913515973582270390130858108921046503368045215309336555935691323907246584471364035087338873750518425015692231288916735557762 (-1114462499271739532553/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_17 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 804082603291490256659132724112362305811897619384762146671156291005960969007469978045536752169112716086604428282744552984581210410603318849276674844949386937964484360108563382115326606101014423151164766329465634194923988560431890082884957900820741 (-561583617988900498491/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_18 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 421157288201793179944304641401302566335263128317073865291727643413700456708267798765501355522953693338766759746534534047620425629740293129823999702168177376290019755887333251732779035641576334263861855406803562648833024411007698222925461215940871 (-1119274187492443682553/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_19 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 785306750948138281969266156406359418373482427034874652720262320761092208287814963010605035029724849260479193191671512427876859705084660746664367341060048406239618349569900811484991660522270400713524029214780840987884152666934067538507886954443008 (-2261153100961898663253/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_20 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 335601453641668195797479226247435005905118138509063173314277798916704940580841323338830643351970679596496071732976818305157865622169451912225510635440022099695492159848764575805375769602336096001380720985506119944844092709183773349368497793155329 (-2240027968375434023661/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_21 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 583272451411654496915947775872103234412765761088330613624726622469626160601421554959727465228742258634800498170754536406181962951521880043505174865418834665677109713096613581921037908705088451654214821733159469031906442319349919627506687840669826 (-1131382835880502887741/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_2_22 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 259618725911855217534939208985322769836914149175505781705500810136103950097582113017503997143075123678867857321944986729187912045939765985695014991236560166628589492367899517072512685148983354109007536454182777858731249135261974628199021371425285 (-224641535530627277607/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p11_2 : ChartTree 101 8 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_0)
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_1)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_2)))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_4)))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_5)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_6))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_7)
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_8)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_9))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_10)))))
    (.split 1 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_11)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_12))
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_13)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_14))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_15))
          (.split 2 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_16)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_17))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_18)))
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_19)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_20))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_21))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_2_22))))

private theorem support_Hlawka330_advB3Span2Cap64p11_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p11_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_0.Valid model_Hlawka330_advB3Span2Cap64p11_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p11_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_1.Valid model_Hlawka330_advB3Span2Cap64p11_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p11_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_2.Valid model_Hlawka330_advB3Span2Cap64p11_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p11_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_3.Valid model_Hlawka330_advB3Span2Cap64p11_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p11_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_4.Valid model_Hlawka330_advB3Span2Cap64p11_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p11_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_5_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_5.Valid model_Hlawka330_advB3Span2Cap64p11_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p11_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_6_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_6.Valid model_Hlawka330_advB3Span2Cap64p11_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p11_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_7_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_7.Valid model_Hlawka330_advB3Span2Cap64p11_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p11_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_8_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_8.Valid model_Hlawka330_advB3Span2Cap64p11_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p11_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_9_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_9.Valid model_Hlawka330_advB3Span2Cap64p11_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p11_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_10_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_10.Valid model_Hlawka330_advB3Span2Cap64p11_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p11_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_11_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_11.Valid model_Hlawka330_advB3Span2Cap64p11_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p11_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_12_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_12.Valid model_Hlawka330_advB3Span2Cap64p11_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p11_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_13_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_13.Valid model_Hlawka330_advB3Span2Cap64p11_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p11_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_14_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_14.Valid model_Hlawka330_advB3Span2Cap64p11_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p11_2_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_15_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_15.Valid model_Hlawka330_advB3Span2Cap64p11_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p11_2_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_16_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_16.Valid model_Hlawka330_advB3Span2Cap64p11_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p11_2_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_17_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_17.Valid model_Hlawka330_advB3Span2Cap64p11_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p11_2_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_18_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_18.Valid model_Hlawka330_advB3Span2Cap64p11_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p11_2_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_19_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_19.Valid model_Hlawka330_advB3Span2Cap64p11_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p11_2_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_20_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_20.Valid model_Hlawka330_advB3Span2Cap64p11_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p11_2_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_21_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_21.Valid model_Hlawka330_advB3Span2Cap64p11_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p11_2_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_2_22_valid : leaf_Hlawka330_advB3Span2Cap64p11_2_22.Valid model_Hlawka330_advB3Span2Cap64p11_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p11_2_22 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p11_2 : tree_Hlawka330_advB3Span2Cap64p11_2.Valid model_Hlawka330_advB3Span2Cap64p11_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p11_2_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p11_2_1_valid,leaf_Hlawka330_advB3Span2Cap64p11_2_2_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p11_2_3_valid,leaf_Hlawka330_advB3Span2Cap64p11_2_4_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p11_2_5_valid,leaf_Hlawka330_advB3Span2Cap64p11_2_6_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p11_2_7_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p11_2_8_valid,leaf_Hlawka330_advB3Span2Cap64p11_2_9_valid⟩,leaf_Hlawka330_advB3Span2Cap64p11_2_10_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p11_2_11_valid,leaf_Hlawka330_advB3Span2Cap64p11_2_12_valid⟩,⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p11_2_13_valid,leaf_Hlawka330_advB3Span2Cap64p11_2_14_valid⟩,leaf_Hlawka330_advB3Span2Cap64p11_2_15_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p11_2_16_valid,leaf_Hlawka330_advB3Span2Cap64p11_2_17_valid⟩,leaf_Hlawka330_advB3Span2Cap64p11_2_18_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p11_2_19_valid,leaf_Hlawka330_advB3Span2Cap64p11_2_20_valid⟩,leaf_Hlawka330_advB3Span2Cap64p11_2_21_valid⟩,leaf_Hlawka330_advB3Span2Cap64p11_2_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p11_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p11_2.orders model_Hlawka330_advB3Span2Cap64p11_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p11_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p11_2.orders model_Hlawka330_advB3Span2Cap64p11_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p11_2.orders model_Hlawka330_advB3Span2Cap64p11_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p11_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_2_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_2_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p11_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p11_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p11_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p11_2.signs i (model_Hlawka330_advB3Span2Cap64p11_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p11_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p11_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p11_2 valid_Hlawka330_advB3Span2Cap64p11_2
private def model_Hlawka330_advB3Span2Cap64p11_3 : ChartReplay 64 51 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 537768556805208838006283358475738051803052957860072736750864395590035662241559229611388425390753427438120459220523086017053996371071031564650273413391564459580351037978267427945113766947512571676450601594683007551420877797604940924366001190077161081553590197174681162931698143259038624486083192016452496194629206387380216774292334791451375801568080414767217010984942694282884002736913853442769369017227766713699018930538828773672977189993391613433621999588138486453294798191521557551732184621618589949100291301338006687259506061196338566657855836193156316793409289513058158199390400971227650499614931827598584798946302329807547190808795336730963273586082443285557003959950217851457879076068568707581186898687908326620179455314025910933726509950159543968462631033673686318175552796652456927981145890857827256929098313934470598043707982966664595664821636125001207666487985380525957517653424450853680382649827330435306784973892952113130730466472621476871304555681425767187169480096407542395607559455901748038304152915565222462404201681592965731156064852850203857369574496458395159068531576195608500132901218655211732899086614761984827027284626037176426215404549526158838918600929172660662737363191859960073760100253843819082109970895207599815747538315557226592300841531117254629405823607782578932233824810380358475734558796 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p11_0_0,cap_Hlawka330_advB3Span2Cap64p11_0_2,cap_Hlawka330_advB3Span2Cap64p11_0_6,cap_Hlawka330_advB3Span2Cap64p11_0_1,cap_Hlawka330_advB3Span2Cap64p11_0_3,cap_Hlawka330_advB3Span2Cap64p11_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p11_3_0 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 161493241347919496345716167780046092207221117841530517673257070269893318721549379604267560584657970955659069851704843334683413064751445438692822824525602804582735583045944764034996809316195427394966976097043041103130456212100960499623733293289728 (-553035371894304747543/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_3_1 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 1614903156308031016092377580783851936203542633025600755779264771778895693681160947153022534941522123842843436992225328072535979597293060863560838772393727515010521921116515843596706578069912671823355843085027987782605114226499242056923597146915072 (-140605733103314293683/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_3_2 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 2673016792167188465188300493132195260419172387278818961800791816703440829655747267620604968497487928969262563575791540529399884388937058848439119494989138013006166983610314111392947358612592504063201789455319526644041744766332999140935674509959298 (-138820191268345243923/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_3_3 : ReplayLeaf 51 6 := (decodeReplayLeaf 15 194223162402274079073179672954546461883219350101149176462460122979361367219457255986855413080708766957374122275630231912609538938815030166627740379506774583293928271628198385107535315974010286026816869187538439496718165260946231553 (-113086882068450908409/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_3_4 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 2465663318539258429812605043675197093563627246427328170885407891348672165476756862484945940501642190654026415786524679104978024969447776113451264970435527910985063857176443563868279836242051111505850631538718695350334949250410363122520667042201730 (-2223263327395236603/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_3_5 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 1565884628692077848772646006349901517696872685761411987759120324282402015132532405233430136250708903611918039117327289039168558406323101003221423748119713271971812080800352043643112446277669571746165879134979369187386647442434189194378960172880002 (-549766790742378108261/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_3_6 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 1047287984911300555377491774964699021857542434323578444716436461866448337720349285611419621342793458252140203934706292713103383338755437094069092391562873834793572518589812089269117947213697987329842770452292809527459751298410599527575704393646209 (-45053161898459941227/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_3_7 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 2791444010408488261817525778090407229017792771264179835823267026088985017846003717929318559010857451424645113066992426048852456271427885625647075906896300632661426208541391428860906215084785647284669898177642052989886197316220263429835062828155010 (-1080720979654601401431/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_3_8 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 541304515556667564166972117515388023103636738743121588462725217566579131500673868186294257735894990462948334431479161906285473638518800034881747901965754589599751780039237844611638834280149113814606832637282898683516365111772784799877461202473090 (-139680373863503340177/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_3_9 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 751632757123467310780709481648977169833838206272356048212241083961255523919904791300223624069294782916713190639469209236878046685612980804363652813566711552802423491702535818825070390205179594625454911595948553592420363571966415819403099832426626 (-280571669682874050477/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_3_10 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 747243979420857663592590545692671437932509649251945954772529500356357117072336527581695636020683833680911936879963950111895189113503210206971386194795510381238637108025805151546472855926188181148257098179054984310058116773341879649320807221059714 (-1120849948867442942151/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_3_11 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 2131904191119497783156388320232336438436158962283075457252745720303154276819257477229793720759405012195496061264397538156966936285464619365762316178382896379728277012651287813873267882762273445128609105061649982309321784736409944604651350190141570 (-138579357786240165261/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p11_3_12 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 942303587954411263313723204758737410646342727509221501594481474669223837099957209773939263513318245325229624324483642699682265489602253168379100546303186947715112443701004323521306736364084369076193418252048957866494690332804655579214202447429890 (-8907216498453099/2000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p11_3 : ChartTree 51 6 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_3_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_3_1))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_3_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_3_3)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p11_3_4)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p11_3_5)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p11_3_6))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_3_7))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p11_3_8)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p11_3_9)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p11_3_10))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p11_3_11)))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p11_3_12))

private theorem support_Hlawka330_advB3Span2Cap64p11_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p11_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p11_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p11_3_0.Valid model_Hlawka330_advB3Span2Cap64p11_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p11_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_3_1_valid : leaf_Hlawka330_advB3Span2Cap64p11_3_1.Valid model_Hlawka330_advB3Span2Cap64p11_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p11_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_3_2_valid : leaf_Hlawka330_advB3Span2Cap64p11_3_2.Valid model_Hlawka330_advB3Span2Cap64p11_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p11_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_3_3_valid : leaf_Hlawka330_advB3Span2Cap64p11_3_3.Valid model_Hlawka330_advB3Span2Cap64p11_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p11_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_3_4_valid : leaf_Hlawka330_advB3Span2Cap64p11_3_4.Valid model_Hlawka330_advB3Span2Cap64p11_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p11_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_3_5_valid : leaf_Hlawka330_advB3Span2Cap64p11_3_5.Valid model_Hlawka330_advB3Span2Cap64p11_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p11_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_3_6_valid : leaf_Hlawka330_advB3Span2Cap64p11_3_6.Valid model_Hlawka330_advB3Span2Cap64p11_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p11_3_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_3_7_valid : leaf_Hlawka330_advB3Span2Cap64p11_3_7.Valid model_Hlawka330_advB3Span2Cap64p11_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p11_3_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_3_8_valid : leaf_Hlawka330_advB3Span2Cap64p11_3_8.Valid model_Hlawka330_advB3Span2Cap64p11_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p11_3_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_3_9_valid : leaf_Hlawka330_advB3Span2Cap64p11_3_9.Valid model_Hlawka330_advB3Span2Cap64p11_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p11_3_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_3_10_valid : leaf_Hlawka330_advB3Span2Cap64p11_3_10.Valid model_Hlawka330_advB3Span2Cap64p11_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p11_3_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_3_11_valid : leaf_Hlawka330_advB3Span2Cap64p11_3_11.Valid model_Hlawka330_advB3Span2Cap64p11_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p11_3_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p11_3_12_valid : leaf_Hlawka330_advB3Span2Cap64p11_3_12.Valid model_Hlawka330_advB3Span2Cap64p11_3 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p11_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p11_3_12 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p11_3 : tree_Hlawka330_advB3Span2Cap64p11_3.Valid model_Hlawka330_advB3Span2Cap64p11_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p11_3_0_valid,leaf_Hlawka330_advB3Span2Cap64p11_3_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p11_3_2_valid,leaf_Hlawka330_advB3Span2Cap64p11_3_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p11_3_4_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p11_3_5_valid,leaf_Hlawka330_advB3Span2Cap64p11_3_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p11_3_7_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p11_3_8_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p11_3_9_valid,leaf_Hlawka330_advB3Span2Cap64p11_3_10_valid⟩,leaf_Hlawka330_advB3Span2Cap64p11_3_11_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p11_3_12_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p11_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p11_3.orders model_Hlawka330_advB3Span2Cap64p11_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p11_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p11_3.orders model_Hlawka330_advB3Span2Cap64p11_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p11_3.orders model_Hlawka330_advB3Span2Cap64p11_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p11_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p11_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p11_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p11_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p11_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p11_3.signs i (model_Hlawka330_advB3Span2Cap64p11_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p11_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p11_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p11_3 valid_Hlawka330_advB3Span2Cap64p11_3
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
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p11_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p11_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p11_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p11_3 p ha hb X h

#print axioms solution
