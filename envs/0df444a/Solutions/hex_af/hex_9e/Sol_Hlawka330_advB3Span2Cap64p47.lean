-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p47
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:36:49.558927+00:00
-- url     : https://prove2.me/submissions/453708ba-1851-4729-959f-d775f7433564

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
private def cap_Hlawka330_advB3Span2Cap64p47_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p47_0_0_valid : cap_Hlawka330_advB3Span2Cap64p47_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p47_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p47_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p47_0_1_valid : cap_Hlawka330_advB3Span2Cap64p47_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p47_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p47_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9791358212597/10000000000000:ℚ),(9313609/100000000:ℚ),(5111709/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p47_0_2_valid : cap_Hlawka330_advB3Span2Cap64p47_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p47_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p47_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p47_0_3_valid : cap_Hlawka330_advB3Span2Cap64p47_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p47_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p47_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p47_0_4_valid : cap_Hlawka330_advB3Span2Cap64p47_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p47_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p47_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p47_0_5_valid : cap_Hlawka330_advB3Span2Cap64p47_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p47_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p47_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p47_0_6_valid : cap_Hlawka330_advB3Span2Cap64p47_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p47_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p47_0 : ChartReplay 64 34 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 9172877523975004546469124515292157073479430531952587248223992620717682644462768356677457658145927873169523712630652614699020197164921232495728474717951821159986638437751304997663555348548728737650962392213767609585003120494596846716116575299300342612418669033875122892435118768458268435414156435399953199814039838472356536451533405284399227057447459589161404906826835777816644481216931834666013911831085880608088278738387498044531908936316881911000862898139094843991142316881455794023735529509828938502837558015171897487242434647536174262517359804785347718183819851557597776343955091515903334066304975708487370525573424644928432813547066566273494676783402735721711932279449642051854313948148548310693022478115006588838280947880630504257765723534778222420319540345402195151227573894196206030207996781288626784589750064532208706798753045004852719281407915694239123178858307510828272 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p47_0_0,cap_Hlawka330_advB3Span2Cap64p47_0_1,cap_Hlawka330_advB3Span2Cap64p47_0_2,cap_Hlawka330_advB3Span2Cap64p47_0_3,cap_Hlawka330_advB3Span2Cap64p47_0_4,cap_Hlawka330_advB3Span2Cap64p47_0_5,cap_Hlawka330_advB3Span2Cap64p47_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p47_0_0 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 3926232388870320969921702226277264225515238800119545399643546181149095455992844477919944684464472035546393777530430009453269694135777480264871955244961036780601514255455473197119542718351317085623559039383398986922887771644044406898416465668808960 (-1130526415898146679463/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_0_1 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 3889939662611793897455564034801979797806390926624822003190439116977738511331982853265018134066519702521480565518983953749551205028984544163452542797926899329728907810485395684606195486183658773809631636602154021120682267563960442459716637471703296 (-280019050577531491239/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_0_2 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 3580330859262149391742302179838116101782061864068423980047388620809431034600017853106196732627947346276690194138021353559204442818992825777853842285033677943348227594333930624747495021322761828095551555162987093706069891742951470393811683548287106 (-1030926894027563397/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_0_3 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 3579437657891321276466841650988508197361358913972068321849491951999351744596822078543444599494104676212483558917565463429598302993388248554216079161711351622399107428608210029408046963023553690892380127437680057257356275066302076206368890794803328 (-32208427953674019/7812500000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_0_4 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 3705896864174062995537178225844194252203042599154543002247082746567949668454745626032839755831914655722285626305551809067321611579142591189619477069822413632451974369985378305740782898414305053120605745099540735388433152508000455817444900226879616 (-266770653338783487/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_0_5 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 3761156497017603957699641547372209564195276556590585146619921597723528443725182509387861690585033031472746745484550206513963490684349988790820651321807723102051626951196513130731005205369792161049533609565423965549335460593632637592601396344774784 (-216598828509343437/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_0_6 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 3777377874706810461584346934926814686770783750946263765645110932285177954740363920849058822096306478067118372291650454979808868223606487405514557196384747425889008250176109433800704509499684269253508205672115177664105395445530637793297503703572608 (-1087664960009668617/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_0_7 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 3918296904709635319235173752595698653756884697473279744364035923862032832080460960426546730669551069047972766288201258710410200001173820273075310978232016936138124094271845398338141473789234821016958382613159126362874688211480065220826612791443586 (-1128241444369808769/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p47_0 : ChartTree 34 7 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 0 false
          (.split 2 true
            (.split 0 true
              (.split 1 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p47_0_0)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p47_0_1))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p47_0_2))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p47_0_3))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p47_0_4))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p47_0_5))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p47_0_6))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p47_0_7)

private theorem support_Hlawka330_advB3Span2Cap64p47_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p47_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p47_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p47_0_0.Valid model_Hlawka330_advB3Span2Cap64p47_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p47_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p47_0_1.Valid model_Hlawka330_advB3Span2Cap64p47_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p47_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p47_0_2.Valid model_Hlawka330_advB3Span2Cap64p47_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p47_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p47_0_3.Valid model_Hlawka330_advB3Span2Cap64p47_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p47_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p47_0_4.Valid model_Hlawka330_advB3Span2Cap64p47_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p47_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p47_0_5.Valid model_Hlawka330_advB3Span2Cap64p47_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p47_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p47_0_6.Valid model_Hlawka330_advB3Span2Cap64p47_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p47_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p47_0_7.Valid model_Hlawka330_advB3Span2Cap64p47_0 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p47_0_7 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p47_0 : tree_Hlawka330_advB3Span2Cap64p47_0.Valid model_Hlawka330_advB3Span2Cap64p47_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p47_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p47_0_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_0_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_0_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_0_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_0_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_0_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_0_7_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p47_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p47_0.orders model_Hlawka330_advB3Span2Cap64p47_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p47_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p47_0.orders model_Hlawka330_advB3Span2Cap64p47_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p47_0.orders model_Hlawka330_advB3Span2Cap64p47_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p47_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p47_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p47_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p47_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p47_0.signs i (model_Hlawka330_advB3Span2Cap64p47_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p47_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p47_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p47_0 valid_Hlawka330_advB3Span2Cap64p47_0
private def cap_Hlawka330_advB3Span2Cap64p47_1_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p47_1_1_valid : cap_Hlawka330_advB3Span2Cap64p47_1_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p47_1_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p47_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p47_1_2_valid : cap_Hlawka330_advB3Span2Cap64p47_1_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p47_1_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p47_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p47_1_3_valid : cap_Hlawka330_advB3Span2Cap64p47_1_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p47_1_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p47_1 : ChartReplay 64 36 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 50412188342361919134852673773294561873008415807590236514004722060003691081011914104823296169751633177390938410484906595308048287739917618813160266291272990580978532025915708675441529582129493710022831158734204781927532378888429908586997210220529382884592481154324840082172930013458612531039546632103984769080132457666431812178309443420645784364983717014180764194220962426515980133143721047931840940027370021175457212050509475512173869462846810540914747703631538477635690697039863432515545130186590381260427537584197995390329515285013560296758374435143650275548136528519323853792409602736872526885086041604008446267773886075444879863017471726203928226675415410099893917099656306743838677403545621926303304576511064111039204512741397691753684844783978877996265987224706030673066165313988283511210601534241622383632300315440237737430106478254715505142177115992954253343591836382848295473652722190327116678084997934346160736997207455834 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p47_0_0,cap_Hlawka330_advB3Span2Cap64p47_1_1,cap_Hlawka330_advB3Span2Cap64p47_1_2,cap_Hlawka330_advB3Span2Cap64p47_1_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p47_1_0 : ReplayLeaf 36 4 := (decodeReplayLeaf 16 3929405894895606949125326118975861798610331730992750519915925279235995179846643506923654569580171639928307075994581832294453352739145091932658141826995804225590634125463780921242681846515744392796102066701746175312667666620795591395874068020867202 (-45257606757603340923/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_1_1 : ReplayLeaf 36 4 := (decodeReplayLeaf 16 3628658387835564403626920725454327229184627987260344614131070217818971382759850860512686632731496545001941253437840554912063996419608108566229969320414763551930263193763447899915879481865491408935051553951044584320629921018536725963286111037538432 (-417936968762612391/100000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_1_2 : ReplayLeaf 36 4 := (decodeReplayLeaf 14 169387871054655189958126217562313677129448083219330385834197440780867961567997976542268621700515836381497679716240520718296060950971579689240358685822084945226206706483763665147769399006483775364129150146933694148738 (-481084356020318321/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_1_3 : ReplayLeaf 36 4 := (decodeReplayLeaf 16 3777892223460740277506633018930027878937514695712017505998757719357622279946500860327464489114354759234132332365016851925860704806085554641250873220373988322187942920286963954486381939879470669750517128299143800860829517696306818635968282075127938 (-2175626132237278833/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_1_4 : ReplayLeaf 36 4 := (decodeReplayLeaf 16 3883102890110513275365112537154067380515230842207790402643703026438940728288366076671974315901942170561415534306460750714437088570214627859927757959097079183201950609310464597238184753399324522932651850307489113201679982057410548426555908434206850 (-2236215258323836731/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_1_5 : ReplayLeaf 36 4 := (decodeReplayLeaf 16 3863854624572750475839943668881145798606755904875489018573917907921408191729610853640161568628828639172883907543393356991475100730485577807002990021761790198810066419577428670727916360368011250335333327028863146810489999876416765072578874803437696 (-1112565222204947349/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_1_6 : ReplayLeaf 36 4 := (decodeReplayLeaf 16 3892855356110295831345349083889938557031694925026195625028989744124632698084838997872299380826201294125931920617558019619604250316570659061461163511208775250962931925967664928039437203905048314486683003084445678246011211239302282953836363087343744 (-560457880575332637/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p47_1 : ChartTree 36 4 :=
  .split 2 true
    (.split 1 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p47_1_0)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p47_1_1))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p47_1_2))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p47_1_3))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p47_1_4))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p47_1_5))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p47_1_6)

private theorem support_Hlawka330_advB3Span2Cap64p47_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p47_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p47_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p47_1_0.Valid model_Hlawka330_advB3Span2Cap64p47_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p47_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p47_1_1.Valid model_Hlawka330_advB3Span2Cap64p47_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p47_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p47_1_2.Valid model_Hlawka330_advB3Span2Cap64p47_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p47_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p47_1_3.Valid model_Hlawka330_advB3Span2Cap64p47_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p47_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p47_1_4.Valid model_Hlawka330_advB3Span2Cap64p47_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p47_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p47_1_5.Valid model_Hlawka330_advB3Span2Cap64p47_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p47_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p47_1_6.Valid model_Hlawka330_advB3Span2Cap64p47_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p47_1_6 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p47_1 : tree_Hlawka330_advB3Span2Cap64p47_1.Valid model_Hlawka330_advB3Span2Cap64p47_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p47_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p47_1_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_1_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_1_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_1_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_1_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_1_6_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p47_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p47_1.orders model_Hlawka330_advB3Span2Cap64p47_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p47_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p47_1.orders model_Hlawka330_advB3Span2Cap64p47_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p47_1.orders model_Hlawka330_advB3Span2Cap64p47_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p47_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_3_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p47_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p47_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p47_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p47_1.signs i (model_Hlawka330_advB3Span2Cap64p47_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p47_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p47_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p47_1 valid_Hlawka330_advB3Span2Cap64p47_1
private def cap_Hlawka330_advB3Span2Cap64p47_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p47_2_1_valid : cap_Hlawka330_advB3Span2Cap64p47_2_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p47_2_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p47_2_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p47_2_2_valid : cap_Hlawka330_advB3Span2Cap64p47_2_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p47_2_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p47_2_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4895679095981/5000000000000:ℚ),(9313609/100000000:ℚ),(481123/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p47_2_3_valid : cap_Hlawka330_advB3Span2Cap64p47_2_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p47_2_3) (p:=(69/20:ℚ)) (caps:=![⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p47_2_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9791358212597/10000000000000:ℚ),(5111709/100000000:ℚ),(9313609/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p47_2_4_valid : cap_Hlawka330_advB3Span2Cap64p47_2_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p47_2_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p47_2 : ChartReplay 64 40 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1082138654620131184784203550887480664060675467642665253974802094124133478182596031576893548367670748783109784808677182649341743365642741449544886113532992322793584830983997821678543740350283206103424744119915636781029545765448293798133455931546080855590230202500024921863154196550097357567942280397838983110666458438218537091163164918947180130816477905300320287181477476408935478710122461175149513595340044240398929583757440295833894782667753758063245083547615946148401346559559406671123354957126886687405093567304048267449403656244109584830589916535547953143924095596901329385194081383409608057342320503225011670101474622401022574440727627198888085729159607494545373022317890974249212908045838050706619935206687346980497678793952927817476086713945168238486756210369226852260344025364303359344695884483481998027620666480995338247708760647703620984126781197693618789361990851739809774697257568750929500556600686111012607125603171110828548144712345140779611466947899972466182682678003890457334992775112126036255951524108645048713118928808 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p47_0_0,cap_Hlawka330_advB3Span2Cap64p47_2_1,cap_Hlawka330_advB3Span2Cap64p47_2_2,cap_Hlawka330_advB3Span2Cap64p47_2_3,cap_Hlawka330_advB3Span2Cap64p47_2_4,cap_Hlawka330_advB3Span2Cap64p47_1_1,cap_Hlawka330_advB3Span2Cap64p47_1_2,cap_Hlawka330_advB3Span2Cap64p47_0_6,cap_Hlawka330_advB3Span2Cap64p47_1_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p47_2_0 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3928227818236291917929408229557211701683968859106090126284413357481177734308325710701453443263344930763243333352879676954675771168740334935737713828255230951858909434155638405978956501463174879728415946911450389434971698143440498128828587747278976 (-2262201984444629997/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_2_1 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3894511628382788399066185453391801231786412653772721848109489640791839715290664248370369089388925752428859065399037097941552974230896585848999636541392259573643574799314946158213046174662866849866618095702680127650171256321068407813978559617183874 (-448557072235152751917/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_2_2 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3823868365303966317561105636336222860480621246797742479382877165388500686649568345934659447152003901680177287311246400898288373273206123525824371713336616677594632822180415263604116010526581569819861076488628243406623816157053353768421746407338114 (-275262879447731739/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_2_3 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3871051261477955137488737947290609026597205634115744173447516129829940767692456125991537546766347167049250605570420125701827162682255598602401520273256108239437193084264339633521507249794114619534024336949384808738237147342824143875529244879233152 (-2229274879107139341/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_2_4 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3613723285758619932514514499592483063662691481906994574533324910015589838457758995438876007935917606614332886402999443106128188808604095443148302516680950151754522253333694219064754227487997254257372579256564105531475286642913582509678728484438144 (-416216791687119441/100000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_2_5 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3344913301749041078196024228470688578412338341975016629873735053418802103733000383483965773851782408509016365352966020640084501040259764876171580634758957145779755379244488982888619322983886795215445355052042596846589599269291147171482049074466946 (-9631403317935567/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_2_6 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3751398196505191843993721710881984251408871287331600505554044711906437529170249461992491339907699321392533253385588133395837113428922012948664714897527452339205903691591338438784659274152006543605340197875420203426099107838253568968135114804621575 (-2224856086236347531781/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_2_7 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3676891782798977499047010309718547000528604892740765417070385690573328229741656498410600336660870286125509870787502072095478613937236832653497337539878817457821747550106600256134971459148284301184609721955659418160913178026169804798416283252686976 (-2234716430043858213/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_2_8 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3835198676265860667723128088949701629414937484370286477426031381237119513269981027157502123470778726330630765947582877248457941254923506812439189804573555228344491320138681146714092148349859624275494046847650660745702496086547027791213808629973122 (-17254905990228603/3906250000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_2_9 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3922556281257156999028476198045031697179134299953810121942584747413338450942375930079453223594215265070290283051656580640707415097265378766111679505768968242707383448108441604107924472632400659766051173961296775070036358276051134897781065517977734 (-1129467882971220741/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p47_2 : ChartTree 40 9 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.split 1 true
                  (.split 2 false
                    (.leaf leaf_Hlawka330_advB3Span2Cap64p47_2_0)
                    (.leaf leaf_Hlawka330_advB3Span2Cap64p47_2_1))
                  (.leaf leaf_Hlawka330_advB3Span2Cap64p47_2_2))
                (.leaf leaf_Hlawka330_advB3Span2Cap64p47_2_3))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p47_2_4))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p47_2_5))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p47_2_6))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p47_2_7))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p47_2_8))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p47_2_9)

private theorem support_Hlawka330_advB3Span2Cap64p47_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p47_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p47_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p47_2_0.Valid model_Hlawka330_advB3Span2Cap64p47_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p47_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p47_2_1.Valid model_Hlawka330_advB3Span2Cap64p47_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p47_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p47_2_2.Valid model_Hlawka330_advB3Span2Cap64p47_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p47_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p47_2_3.Valid model_Hlawka330_advB3Span2Cap64p47_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p47_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p47_2_4.Valid model_Hlawka330_advB3Span2Cap64p47_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p47_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_2_5_valid : leaf_Hlawka330_advB3Span2Cap64p47_2_5.Valid model_Hlawka330_advB3Span2Cap64p47_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p47_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_2_6_valid : leaf_Hlawka330_advB3Span2Cap64p47_2_6.Valid model_Hlawka330_advB3Span2Cap64p47_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p47_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_2_7_valid : leaf_Hlawka330_advB3Span2Cap64p47_2_7.Valid model_Hlawka330_advB3Span2Cap64p47_2 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p47_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_2_8_valid : leaf_Hlawka330_advB3Span2Cap64p47_2_8.Valid model_Hlawka330_advB3Span2Cap64p47_2 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p47_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_2_9_valid : leaf_Hlawka330_advB3Span2Cap64p47_2_9.Valid model_Hlawka330_advB3Span2Cap64p47_2 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_2) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p47_2_9 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p47_2 : tree_Hlawka330_advB3Span2Cap64p47_2.Valid model_Hlawka330_advB3Span2Cap64p47_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p47_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p47_2_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_2_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_2_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_2_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_2_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_2_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_2_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_2_8_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_2_9_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p47_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p47_2.orders model_Hlawka330_advB3Span2Cap64p47_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p47_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p47_2.orders model_Hlawka330_advB3Span2Cap64p47_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p47_2.orders model_Hlawka330_advB3Span2Cap64p47_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p47_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_2_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_2_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_2_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_2_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_3_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p47_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p47_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p47_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p47_2.signs i (model_Hlawka330_advB3Span2Cap64p47_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p47_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p47_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p47_2 valid_Hlawka330_advB3Span2Cap64p47_2
private def model_Hlawka330_advB3Span2Cap64p47_3 : ChartReplay 64 19 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 106849004690879893734394708359709537244757642543610146257564499822339901012881587435547505782129974097176147121758360449603164957809251934723190874728511658316278879599757262073755392285526804296763340674171074832486945726476405279083567619412658589510599802823600015178009966927932738871560886965783221387217281791953782364492063549336709011154862215515626909317839422362636340066009168870036611154641168139759210357048465327678719878432746133933516973735122641209275283861768106535019886681 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p47_0_6,cap_Hlawka330_advB3Span2Cap64p47_0_0,cap_Hlawka330_advB3Span2Cap64p47_1_1,cap_Hlawka330_advB3Span2Cap64p47_1_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p47_3_0 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 3928463178308227780883739727689000641429788665945692462511788697735579337684569340917218920331622209890429371262110646877554095797736205082002259361233736070569837212977676547059535606318014072571531045172209930981139063130837477137915621496623234 (-282792181004532369/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_3_1 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 3779143908748130812096496945195104975277670048746416383300643289996322443668643188242473815411174175409921461940503577535768872341012868044422056205529538690691544206399363899498601723508285979206673268572223853160999555312058455525660556669190400 (-43526939327202567/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_3_2 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 3602907818442350868410849221348536454277902910825920119377800093909564436203235898559118591446799822408837198353160509156635263219129091847059056890315937813193085470878510102005744459757405346022399624287122250775607678917625330288414731422576774 (-1037427761167753389/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p47_3 : ChartTree 19 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p47_3_0)
      (.leaf leaf_Hlawka330_advB3Span2Cap64p47_3_1))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p47_3_2)

private theorem support_Hlawka330_advB3Span2Cap64p47_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p47_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p47_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p47_3_0.Valid model_Hlawka330_advB3Span2Cap64p47_3 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p47_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_3_1_valid : leaf_Hlawka330_advB3Span2Cap64p47_3_1.Valid model_Hlawka330_advB3Span2Cap64p47_3 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p47_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_3_2_valid : leaf_Hlawka330_advB3Span2Cap64p47_3_2.Valid model_Hlawka330_advB3Span2Cap64p47_3 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p47_3_2 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p47_3 : tree_Hlawka330_advB3Span2Cap64p47_3.Valid model_Hlawka330_advB3Span2Cap64p47_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p47_3_0_valid,leaf_Hlawka330_advB3Span2Cap64p47_3_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_3_2_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p47_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p47_3.orders model_Hlawka330_advB3Span2Cap64p47_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p47_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p47_3.orders model_Hlawka330_advB3Span2Cap64p47_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p47_3.orders model_Hlawka330_advB3Span2Cap64p47_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p47_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p47_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p47_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p47_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p47_3.signs i (model_Hlawka330_advB3Span2Cap64p47_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p47_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p47_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p47_3 valid_Hlawka330_advB3Span2Cap64p47_3
private def model_Hlawka330_advB3Span2Cap64p47_4 : ChartReplay 64 18 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1999842963668923461969186950778962896376971370926717243187748344095438780293757139987009779562595781176263885009701465826932530933754200647594620336763611183127774889222811081484511046329482862242885678640969699843042746281300369938604151977342573872159636646523713135910621144493244047400501205722607689842314939166027988413432220819094600043017910063701334767420001469812956296949235213584761461261376390205424796208311154465706823563304016351416889430501124667105 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p47_0_0,cap_Hlawka330_advB3Span2Cap64p47_1_3,cap_Hlawka330_advB3Span2Cap64p47_1_1,cap_Hlawka330_advB3Span2Cap64p47_0_6,cap_Hlawka330_advB3Span2Cap64p47_1_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p47_4_0 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3930269038107625509797768064217308580653892564048512121819504769462884538040134133660971087652919511239347350805742869562413061321249643707277948035312914111539845040144295693966498590841386063765789324598549766366337328420486220330645192092086400 (-452675487758673369/100000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_4_1 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3782944650927940630126243777160959124592319753756385739688368268644685755707937372334744712406071585511931243578697962246794339040983498787893756612549476243954723932636082486102550265924259149105580451430691705119065735963863357184436495772819586 (-2178535772441484543/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_4_2 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3585100078444473202316297534060738051356217301430613959668515006118925567199978241080440622242877550689803059840291059638333904763928399431933859565706079134498562773429934243552475133802473031263926010614490312594136776970334969073287629842313475 (-1032300149548494636963/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_4_3 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3674589286158986079761938017965075182731913125938149281546090923227570708431726996155006067126926591736233240396670439651721232161926108394906315130673201222705632278520190017784881069603244458592794200150274431129881485248821800567925672073490560 (-1058067824525518083/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p47_4 : ChartTree 18 5 :=
  .split 2 true
    (.split 1 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p47_4_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p47_4_1))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p47_4_2))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p47_4_3)

private theorem support_Hlawka330_advB3Span2Cap64p47_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p47_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p47_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p47_4_0.Valid model_Hlawka330_advB3Span2Cap64p47_4 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p47_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_4_1_valid : leaf_Hlawka330_advB3Span2Cap64p47_4_1.Valid model_Hlawka330_advB3Span2Cap64p47_4 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p47_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_4_2_valid : leaf_Hlawka330_advB3Span2Cap64p47_4_2.Valid model_Hlawka330_advB3Span2Cap64p47_4 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_4) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p47_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_4_3_valid : leaf_Hlawka330_advB3Span2Cap64p47_4_3.Valid model_Hlawka330_advB3Span2Cap64p47_4 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_4) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p47_4_3 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p47_4 : tree_Hlawka330_advB3Span2Cap64p47_4.Valid model_Hlawka330_advB3Span2Cap64p47_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p47_4_0_valid,leaf_Hlawka330_advB3Span2Cap64p47_4_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_4_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_4_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p47_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p47_4.orders model_Hlawka330_advB3Span2Cap64p47_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p47_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p47_4.orders model_Hlawka330_advB3Span2Cap64p47_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p47_4.orders model_Hlawka330_advB3Span2Cap64p47_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p47_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p47_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p47_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p47_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p47_4.signs i (model_Hlawka330_advB3Span2Cap64p47_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p47_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p47_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p47_4 valid_Hlawka330_advB3Span2Cap64p47_4
private def cap_Hlawka330_advB3Span2Cap64p47_5_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p47_5_6_valid : cap_Hlawka330_advB3Span2Cap64p47_5_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p47_5_6) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p47_5 : ChartReplay 64 79 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 58007213216553827854108299709407208603375365934478897249757431731532270239670062872999122680441641211756537020661117439289061451067775400522780725993020007722122304875342896631675398454740716203947482232081885310301014496160352135034011202128898444573923703033140257348581098406538303162712888174023055988395081459928677941436424393780741810573232467753615533508640632393013732368019130436021615145201296051541337735252324272857291129435952440693134945378562371231386025026594923067232736859341736937397891259073961415781034955733654396112305311479194832803430979143434633369780603698975726865495280094800501166789954750756478013557207499867211554652151899689434889892913761024583630830229255374875995303807108644940538770819851806477275711763534545646051553251601510970773819247901498513648247271877663039092968914730755066782979436874974106218959843027509551663488780722782915237156045966991391920435768330189502561549379045421080662615871396355199236969732439435955750600388696092976250198917096824111851365423665033608592928255218389919579573464955312179990329062516723889509061467987139511228342706357869866354250802384917483737765097308250594662469954669089920906704364196515955442057754862864669867585257166983627701090821162893310935112696220084210539052051920660452339834505854019563047798550484315177865742050849408664276686647042138583643450235292376849258472970643178185298267222922419620522140126731516172683278869215458915636428760712724452403745256156757078881666913515326046424316776896300555996022693357701967092091837670764495299426763502563562710646745699878140220172106930779774711482118135759715990011170616496892627375063630389373974768816773416678020180735062925585607717425910048025989785984877293069504612546708204255515572889921133916394590891787221993065631677952387208591654526450675991255680312855568601059148209221815385779858465152482706668291980191745379375644390018230668752116658235826922755305461870105233252263779832569329644659478537738969587707765701420183153927335924676463454866550949809301520561516730781 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p47_0_0,cap_Hlawka330_advB3Span2Cap64p47_0_3,cap_Hlawka330_advB3Span2Cap64p47_0_5,cap_Hlawka330_advB3Span2Cap64p47_1_1,cap_Hlawka330_advB3Span2Cap64p47_1_3,cap_Hlawka330_advB3Span2Cap64p47_1_2,cap_Hlawka330_advB3Span2Cap64p47_5_6,cap_Hlawka330_advB3Span2Cap64p47_0_6,cap_Hlawka330_advB3Span2Cap64p47_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p47_5_0 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3930378773829522847222071110341692416542740341423834073734892802608481735960335139805317692547996274602833222324656761899127784608607925624820240774261150570591148003638344654375406710834623447751637117915957179128086735643266485238220632561254656 (-22634406351329313/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_5_1 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3661745987094112279286570764575960564658509285081501383433248578511921453065358367410947888597634516284665026703634646155273197230759575414520016853859759546169247499985787236115125637203861353036966422124668201429848923740511925871392953378889858 (-32949053705232999/7812500000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_5_2 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3783678445078734261744407465807167481821381079649325092519448647782275778404045422986577685139649698267486299051347016927164616548221240920836391104635465512454024806495071673513112455515332782272147868360616586514555618618363502523288416936079618 (-272369789091117897909/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_5_3 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3811592524686102589841216894685286305746054331187019304082044356960475809418714998315174388489962916798357517295873310471559640665371069815539058864814019477292426715178413909833251507815124126501653595296924408680687010613386188603367011740778754 (-548758400488782050733/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_5_4 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3796287373855064783718668990690739119924524508620248818257297587444745985047487133156959028459487021159924734407262007108873423170952197105156965368846614061015989509037640886656701156603347315106095846497123654475664119336321825047970240147718402 (-34159681586063451/7812500000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_5_5 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3808587307884453512478819229449871409800449399377661601557577551442107489863533400713468327361632805040785581697141076937579094283884309513380281022929480671247659972399154472758499069899398793418606882380810249422561192841835458199679561824346240 (-1096651480284768849/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_5_6 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3915034917258456730635777420870381138688778535073929924315700428435427571637677370099460760755540131782563074533377977924043963767823019510181144088237767913839639790441836550522612292626662470846216251614775091257356268221496338746348408280617222 (-225460434238492408479/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_5_7 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3816013548489759556422067255391954885129091002846008442901222414884377101927338889148565355540672688358548978333946995884279770852371986512574193241715348443818090560539597010754124155811224971038654471666921349880065414051874738428093772160008450 (-549394897504198647/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_5_8 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3783215773436659241590701356536332633471794707671097291685118414218628408345399599286158895946301031840546703767751857361591958476957843104133110609528243902310459668748032514175409941532320455926808393529624237176789100902331380873771158214770944 (-54467296372151934537/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_5_9 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3768572214662633480941133794368963381858163183404023865404940390439502813953396349115627798399259724065195348982568495290696000436788258082319480557553691845435228452562892889064408750896750810600876688412019963755430089504187484088885916074270849 (-1085129458368656062281/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_5_10 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3825178838515478068163139658792488886316995509323822275503234910257350410369957764589633641065649255882041714762638992853089887783536795702016936734764811986366930302251979203224450265966295451082039090252074622629971341853304227280839731691979016 (-13767860777714894313/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_5_11 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3788962820469860585625691288017034060324182709406043085396215144108468453616037434212706189933392888364243859488220260815574225832171437239686907967718821901167181658854223083525937460579394379552445986499204823287876458073175184360256879601680515 (-272750185957705586319/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_5_12 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 2355169787220378008359881660158293184441178928165594719107835021968615217690803283384435720018227150742027805530751853861081118721692717569495580552915921509863410295920944021067083096301352012144779229772450104480244118563497475993896706217312518 (-282861856568987188911/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p47_5 : ChartTree 79 9 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p47_5_0)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p47_5_1))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p47_5_2))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p47_5_3))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p47_5_4))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p47_5_5)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p47_5_6)))
    (.split 0 false
      (.split 2 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p47_5_7)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p47_5_8)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p47_5_9)))
      (.split 2 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p47_5_10)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p47_5_11)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p47_5_12))))

private theorem support_Hlawka330_advB3Span2Cap64p47_5 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p47_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p47_5_0_valid : leaf_Hlawka330_advB3Span2Cap64p47_5_0.Valid model_Hlawka330_advB3Span2Cap64p47_5 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p47_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_5_1_valid : leaf_Hlawka330_advB3Span2Cap64p47_5_1.Valid model_Hlawka330_advB3Span2Cap64p47_5 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p47_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_5_2_valid : leaf_Hlawka330_advB3Span2Cap64p47_5_2.Valid model_Hlawka330_advB3Span2Cap64p47_5 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p47_5_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_5_3_valid : leaf_Hlawka330_advB3Span2Cap64p47_5_3.Valid model_Hlawka330_advB3Span2Cap64p47_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p47_5_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_5_4_valid : leaf_Hlawka330_advB3Span2Cap64p47_5_4.Valid model_Hlawka330_advB3Span2Cap64p47_5 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p47_5_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_5_5_valid : leaf_Hlawka330_advB3Span2Cap64p47_5_5.Valid model_Hlawka330_advB3Span2Cap64p47_5 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p47_5_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_5_6_valid : leaf_Hlawka330_advB3Span2Cap64p47_5_6.Valid model_Hlawka330_advB3Span2Cap64p47_5 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p47_5_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_5_7_valid : leaf_Hlawka330_advB3Span2Cap64p47_5_7.Valid model_Hlawka330_advB3Span2Cap64p47_5 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p47_5_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_5_8_valid : leaf_Hlawka330_advB3Span2Cap64p47_5_8.Valid model_Hlawka330_advB3Span2Cap64p47_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p47_5_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_5_9_valid : leaf_Hlawka330_advB3Span2Cap64p47_5_9.Valid model_Hlawka330_advB3Span2Cap64p47_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p47_5_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_5_10_valid : leaf_Hlawka330_advB3Span2Cap64p47_5_10.Valid model_Hlawka330_advB3Span2Cap64p47_5 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p47_5_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_5_11_valid : leaf_Hlawka330_advB3Span2Cap64p47_5_11.Valid model_Hlawka330_advB3Span2Cap64p47_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p47_5_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_5_12_valid : leaf_Hlawka330_advB3Span2Cap64p47_5_12.Valid model_Hlawka330_advB3Span2Cap64p47_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p47_5_12 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p47_5 : tree_Hlawka330_advB3Span2Cap64p47_5.Valid model_Hlawka330_advB3Span2Cap64p47_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p47_5_0_valid,leaf_Hlawka330_advB3Span2Cap64p47_5_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_5_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_5_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_5_4_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p47_5_5_valid,leaf_Hlawka330_advB3Span2Cap64p47_5_6_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p47_5_7_valid,⟨leaf_Hlawka330_advB3Span2Cap64p47_5_8_valid,leaf_Hlawka330_advB3Span2Cap64p47_5_9_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p47_5_10_valid,⟨leaf_Hlawka330_advB3Span2Cap64p47_5_11_valid,leaf_Hlawka330_advB3Span2Cap64p47_5_12_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p47_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p47_5.orders model_Hlawka330_advB3Span2Cap64p47_5.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p47_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p47_5.orders model_Hlawka330_advB3Span2Cap64p47_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p47_5.orders model_Hlawka330_advB3Span2Cap64p47_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p47_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_5_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p47_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p47_5.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p47_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p47_5.signs i (model_Hlawka330_advB3Span2Cap64p47_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p47_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p47_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p47_5 valid_Hlawka330_advB3Span2Cap64p47_5
private def model_Hlawka330_advB3Span2Cap64p47_6 : ChartReplay 64 26 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 6637035985565019774703179839735213885220550623227021818194302475238064932263981620265909511645396901505112688956987970468838692497047352645749403994582270647636404949263865592700836996048443452707666194794243719097572438560551790659838306659255133013397026430532024966297287956911736549591701446637383144429924138217106325043992257106812655717948920610599995826120373697400174344730981633558974703392916654760071862701526225986640327178383118299033085946760170581415935207916941533835678898424050156553267807634863231685019771751253489249843788333267299970001376938771157892871345665699855322669252525898940816482582135346926250402716435834814254661683778719708475064472008 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p47_0_0,cap_Hlawka330_advB3Span2Cap64p47_0_3,cap_Hlawka330_advB3Span2Cap64p47_0_5,cap_Hlawka330_advB3Span2Cap64p47_1_1,cap_Hlawka330_advB3Span2Cap64p47_0_4,cap_Hlawka330_advB3Span2Cap64p47_1_3,cap_Hlawka330_advB3Span2Cap64p47_1_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p47_6_0 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 3930339416916209995340980450816731725100069301572948438631872233285607764487168445084885707845882339414299085551474651623710068306621269666604362907792723794727248308601903305364538731155198718163870183636297720793859174966248558000598817874870528 (-141463621299634197/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_6_1 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 3609383606521658269431404152830760213183141801238706718335569518758781364608998487602191310889987679119836241737684990640172910258747312165646431664011853397824950005378137238936875527999995857743881393930382358053592390480705065851745740474093698 (-12991154815410741/3125000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_6_2 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 3796621920641689376673276313526569135714720312326077801194220918467141569334368728924299746601535724192764261582092502771049371158991985026990050550258981035901337057321060311519156553844138491627153895239240953825540879513481568997393230044561666 (-1093206116383539939/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_6_3 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 3767592641667352744791779817802603501747738071331661173868541863948951812141456437000891330136969334084119801450745689230293196670742045452663432509132546058518352527119675381935317693798857334183386727038612397501519887509734782428884575258923136 (-542423695508130513/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p47_6_4 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 3782634405928292620552036121126549469507794661129154582410488815734618122189113952467682780145382816738219847595634629545590753065827195796990630134536197714952319167765523967571311835601953921096272227304223447931503670791017143849301199031128198 (-1089178537595322639/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p47_6 : ChartTree 26 7 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p47_6_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p47_6_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p47_6_2))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p47_6_3))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p47_6_4)

private theorem support_Hlawka330_advB3Span2Cap64p47_6 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p47_6.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p47_6_0_valid : leaf_Hlawka330_advB3Span2Cap64p47_6_0.Valid model_Hlawka330_advB3Span2Cap64p47_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p47_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_6_1_valid : leaf_Hlawka330_advB3Span2Cap64p47_6_1.Valid model_Hlawka330_advB3Span2Cap64p47_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p47_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_6_2_valid : leaf_Hlawka330_advB3Span2Cap64p47_6_2.Valid model_Hlawka330_advB3Span2Cap64p47_6 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p47_6_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_6_3_valid : leaf_Hlawka330_advB3Span2Cap64p47_6_3.Valid model_Hlawka330_advB3Span2Cap64p47_6 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_6) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p47_6_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p47_6_4_valid : leaf_Hlawka330_advB3Span2Cap64p47_6_4.Valid model_Hlawka330_advB3Span2Cap64p47_6 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p47_6) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p47_6_4 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p47_6 : tree_Hlawka330_advB3Span2Cap64p47_6.Valid model_Hlawka330_advB3Span2Cap64p47_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p47_6_0_valid,leaf_Hlawka330_advB3Span2Cap64p47_6_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_6_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_6_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p47_6_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p47_6 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p47_6.orders model_Hlawka330_advB3Span2Cap64p47_6.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p47_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p47_6.orders model_Hlawka330_advB3Span2Cap64p47_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p47_6.orders model_Hlawka330_advB3Span2Cap64p47_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p47_6.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p47_1_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p47_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p47_6.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p47_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p47_6.signs i (model_Hlawka330_advB3Span2Cap64p47_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p47_6 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p47_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p47_6 valid_Hlawka330_advB3Span2Cap64p47_6
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 7) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 7 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 7 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,true,false]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,true,true]],![![true,true,true],![true,false,true],![false,true,true]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p47_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p47_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p47_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p47_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p47_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p47_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p47_6 p ha hb X h

#print axioms solution
