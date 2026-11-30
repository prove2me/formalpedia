-- Prove2me | solution 1 for Hlawka330.advB3Span2p75
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:17:41.537912+00:00
-- url     : https://prove2.me/submissions/ad3b5805-058a-44f7-a0b2-487a4eece59d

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
private def cap_adv330B3Span2p75_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p75_0_0_valid : cap_adv330B3Span2p75_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p75_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p75_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p75_0_1_valid : cap_adv330B3Span2p75_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p75_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p75_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p75_0_2_valid : cap_adv330B3Span2p75_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p75_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p75_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p75_0_3_valid : cap_adv330B3Span2p75_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p75_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p75_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p75_0_4_valid : cap_adv330B3Span2p75_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p75_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B3Span2p75_0 : ChartReplay 64 28 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 45910316202230473981704947735391226465438539735193476993413339344339342370053285367680499422107172123484060318139416109557713266325576617531138534440512434735768961414835507326936013674828373039553426283310027714724973949175871229892727260857761531891808722149854160638419100737053948738458002172945712471756395731036362121023968792533488193720058363742331575561567060526051455533661490157256921581271481450766926006446747485176316367756614850884618748412940084506402765824776839596204038744516408181629042118075328064185697589400918899377475734317601283298909897124442927047560349148985854135744562210995031213003041400963777956557048717519074412758645607124622338193673357876690599463281994657698227630702345988432130725620 j.val
  caps := ![cap_adv330B3Span2p75_0_0,cap_adv330B3Span2p75_0_1,cap_adv330B3Span2p75_0_2,cap_adv330B3Span2p75_0_3,cap_adv330B3Span2p75_0_4]
  extra := asRow 0 0

private def leaf_adv330B3Span2p75_0_0 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 3927146662208636146841256980383591142577717968170539808667319950444366270285087540836928629270953037293171774569637546262847395299627866173032291533762437464334468192818279518532510593199333309535532258992702898247309301049395690084023463855743106 (-2261579315553541851807/500000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_0_1 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 3479087140261313068858146211512056545819365340839036787561396443730637906397271666181987590165974198944313876256018918192057824317633673583270757332015402466859184961591863284052536954323156869908695507461882603422836285776212528019468371213025408 (-1001774598982487091/250000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_0_2 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 3523177197756495054036829628665807162497694342942424417329620097729510031596423609211491306726874552038930298875893484307333175185077049680536742355216109133528298156763514730905158272388888886992149141842182686493644174016996008904279099526852736 (-2028939918014738397/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_0_3 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 3360528984095973157023154372478377395929911922315625546619032894585825091059375496408910745228170281329508705030249969982462296969419657362921264070117543961063503034444638605695081831824732830515700227691545178055697590836188695168110046491312258 (-193527351428925104631/50000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_0_4 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 3304918420945970851489269736805557634907706390037390601949480247844907776307663665365105782683808613564927992977965044001476716733034263314264796277080052270692401254133677734443977814661441980442086121383351196499097390366363692698808736784900226 (-1903248265264153947/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_0_5 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 3794396653153235516167413857533022865534310632533885664327200186451283670162275549488765636301138536808093628055074159141800988708292815123825899007638528576523337644284041647888790295104809204802287533190736510213966481981775228270371920254738562 (-1092565373485472601/250000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_0_6 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 3785036479986943065413636359734400931743583380743562371975224169726236456898684498194521961990768024788250614487657390916457223991682524559062760520417814806574802298250810053499124143781087887680360291494953813032415166103710923356813639971324034 (-217974039517802913/50000000000000000:ℚ) true)

private def tree_adv330B3Span2p75_0 : ChartTree 28 5 :=
  .split 2 true
    (.split 2 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.split 1 false
              (.leaf leaf_adv330B3Span2p75_0_0)
              (.leaf leaf_adv330B3Span2p75_0_1))
            (.leaf leaf_adv330B3Span2p75_0_2))
          (.leaf leaf_adv330B3Span2p75_0_3))
        (.leaf leaf_adv330B3Span2p75_0_4))
      (.leaf leaf_adv330B3Span2p75_0_5))
    (.leaf leaf_adv330B3Span2p75_0_6)

private theorem support_adv330B3Span2p75_0 : ∀ j, ((model_adv330B3Span2p75_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p75_0_0_valid : leaf_adv330B3Span2p75_0_0.Valid model_adv330B3Span2p75_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv330B3Span2p75_0_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_0_1_valid : leaf_adv330B3Span2p75_0_1.Valid model_adv330B3Span2p75_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B3Span2p75_0_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_0_2_valid : leaf_adv330B3Span2p75_0_2.Valid model_adv330B3Span2p75_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv330B3Span2p75_0_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_0_3_valid : leaf_adv330B3Span2p75_0_3.Valid model_adv330B3Span2p75_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv330B3Span2p75_0_3 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_0_4_valid : leaf_adv330B3Span2p75_0_4.Valid model_adv330B3Span2p75_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_adv330B3Span2p75_0_4 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_0_5_valid : leaf_adv330B3Span2p75_0_5.Valid model_adv330B3Span2p75_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv330B3Span2p75_0_5 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_0_6_valid : leaf_adv330B3Span2p75_0_6.Valid model_adv330B3Span2p75_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B3Span2p75_0_6 (by decide +kernel)

private theorem valid_adv330B3Span2p75_0 : tree_adv330B3Span2p75_0.Valid model_adv330B3Span2p75_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv330B3Span2p75_0_0_valid,leaf_adv330B3Span2p75_0_1_valid⟩,leaf_adv330B3Span2p75_0_2_valid⟩,leaf_adv330B3Span2p75_0_3_valid⟩,leaf_adv330B3Span2p75_0_4_valid⟩,leaf_adv330B3Span2p75_0_5_valid⟩,leaf_adv330B3Span2p75_0_6_valid⟩

theorem middlePrimal_replay_adv330B3Span2p75_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p75_0.orders model_adv330B3Span2p75_0.signs := by
    simpa only [model_adv330B3Span2p75_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p75_0.orders model_adv330B3Span2p75_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p75_0.orders model_adv330B3Span2p75_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p75_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p75_0_0_valid
    · exact cap_adv330B3Span2p75_0_1_valid
    · exact cap_adv330B3Span2p75_0_2_valid
    · exact cap_adv330B3Span2p75_0_3_valid
    · exact cap_adv330B3Span2p75_0_4_valid
  have hExtra : model_adv330B3Span2p75_0.extra.eval (chartPoint p X)≤model_adv330B3Span2p75_0.extra.bound := by
    simp only [model_adv330B3Span2p75_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p75_0.signs i (model_adv330B3Span2p75_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p75_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p75_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p75_0 valid_adv330B3Span2p75_0

private def model_adv330B3Span2p75_1 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 19440765866991781832450629142454286645625839987590635830024537227967281351339392647604869654772975155291 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B3Span2p75_1_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 11 2227558687828421688481504422430255407158989681064480228865225292326491068526768632223559520535055218969593414741061856055674255147116874351287845778215148658549654659073 (-28120440241820903/6250000000000000:ℚ) true)

private def tree_adv330B3Span2p75_1 : ChartTree 4 0 :=
  .leaf leaf_adv330B3Span2p75_1_0

private theorem support_adv330B3Span2p75_1 : ∀ j, ((model_adv330B3Span2p75_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p75_1_0_valid : leaf_adv330B3Span2p75_1_0.Valid model_adv330B3Span2p75_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B3Span2p75_1_0 (by decide +kernel)

private theorem valid_adv330B3Span2p75_1 : tree_adv330B3Span2p75_1.Valid model_adv330B3Span2p75_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B3Span2p75_1_0_valid

theorem middlePrimal_replay_adv330B3Span2p75_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p75_1.orders model_adv330B3Span2p75_1.signs := by
    simpa only [model_adv330B3Span2p75_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p75_1.orders model_adv330B3Span2p75_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p75_1.orders model_adv330B3Span2p75_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p75_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B3Span2p75_1.extra.eval (chartPoint p X)≤model_adv330B3Span2p75_1.extra.bound := by
    simp only [model_adv330B3Span2p75_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p75_1.signs i (model_adv330B3Span2p75_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p75_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p75_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p75_1 valid_adv330B3Span2p75_1

private def model_adv330B3Span2p75_2 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 251266009661847722504357870542963862515079195184318375441994301221531538608040 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B3Span2p75_2_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3916348490054803051612309318525246621716632605178738269036855636544112971322896710671654990440595781811739454614555046884284057093136303304198909297925333990413953401428101005423137164002403652090688721736892436471423552318604205487680066261708834 (-281920102631859813/62500000000000000:ℚ) true)

private def tree_adv330B3Span2p75_2 : ChartTree 3 0 :=
  .leaf leaf_adv330B3Span2p75_2_0

private theorem support_adv330B3Span2p75_2 : ∀ j, ((model_adv330B3Span2p75_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p75_2_0_valid : leaf_adv330B3Span2p75_2_0.Valid model_adv330B3Span2p75_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B3Span2p75_2_0 (by decide +kernel)

private theorem valid_adv330B3Span2p75_2 : tree_adv330B3Span2p75_2.Valid model_adv330B3Span2p75_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B3Span2p75_2_0_valid

theorem middlePrimal_replay_adv330B3Span2p75_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p75_2.orders model_adv330B3Span2p75_2.signs := by
    simpa only [model_adv330B3Span2p75_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p75_2.orders model_adv330B3Span2p75_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p75_2.orders model_adv330B3Span2p75_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p75_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B3Span2p75_2.extra.eval (chartPoint p X)≤model_adv330B3Span2p75_2.extra.bound := by
    simp only [model_adv330B3Span2p75_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p75_2.signs i (model_adv330B3Span2p75_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p75_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p75_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p75_2 valid_adv330B3Span2p75_2
private def cap_adv330B3Span2p75_3_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p75_3_0_valid : cap_adv330B3Span2p75_3_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p75_3_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p75_3_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p75_3_1_valid : cap_adv330B3Span2p75_3_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p75_3_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p75_3_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p75_3_3_valid : cap_adv330B3Span2p75_3_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p75_3_3) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B3Span2p75_3 : ChartReplay 64 21 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2150196488969336150103035862762469907595551986778517473958248787163127412915783959754793567585063508345274783081699335434994510839647475521018943373046267099539695179612421990503954044290992800891257416429819461530572953692853854781816420339392221706908440257509736648501320929352035872553326064237530996851028511585156528575957214363026581144148332078817053619564497784552326555463225515112938070585988795472640412465226323702233139255932184301243646559556250211399574066982013533372503046591853033476258385334188866345665113535914356898281562 j.val
  caps := ![cap_adv330B3Span2p75_3_0,cap_adv330B3Span2p75_3_1,cap_adv330B3Span2p75_0_1,cap_adv330B3Span2p75_3_3]
  extra := asRow 0 0

private def leaf_adv330B3Span2p75_3_0 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3930481841536987644997567305213067252747365888403171023013581502576772458147957530198988072161303721830666028460008446223858821536100613810017855993613099113080926460987396869335406943255411314918308589664796688414849629546388086979223262677971076 (-113175000189829731/25000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_3_1 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3899324215705856589467280406897737228464703014432681678995871903952259041353276931890444936168600127830143644920564045056708496153750241729748523375903341397756972421719229328174484629062526059082744487192480665091261517178829536731440642192802048 (-140347302233009201583/31250000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_3_2 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3711764143842507442307798156860298819414391965404286568893058914539753673815365753143585798769004929400611889763440944255720470638528507242262753869424249096142733880289100224436791365413578367585643923708392804102036701855939304663406075094196352 (-33399125474273820771/7812500000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_3_3 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 2810486010296665067813477584152409620387517391293423639237327783506710926617291308137193051768377341043667555059187060907105330335516635359118472747213552004766144941968997091379166877601411627119631313640844471561899609960235218778814731948884227 (-137579442655606377/31250000000000000:ℚ) true)

private def tree_adv330B3Span2p75_3 : ChartTree 21 4 :=
  .split 2 false
    (.leaf leaf_adv330B3Span2p75_3_0)
    (.split 0 false
      (.leaf leaf_adv330B3Span2p75_3_1)
      (.split 0 true
        (.leaf leaf_adv330B3Span2p75_3_2)
        (.leaf leaf_adv330B3Span2p75_3_3)))

private theorem support_adv330B3Span2p75_3 : ∀ j, ((model_adv330B3Span2p75_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p75_3_0_valid : leaf_adv330B3Span2p75_3_0.Valid model_adv330B3Span2p75_3 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_3) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv330B3Span2p75_3_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_3_1_valid : leaf_adv330B3Span2p75_3_1.Valid model_adv330B3Span2p75_3 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_3) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false) leaf_adv330B3Span2p75_3_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_3_2_valid : leaf_adv330B3Span2p75_3_2.Valid model_adv330B3Span2p75_3 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_adv330B3Span2p75_3_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_3_3_valid : leaf_adv330B3Span2p75_3_3.Valid model_adv330B3Span2p75_3 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true) leaf_adv330B3Span2p75_3_3 (by decide +kernel)

private theorem valid_adv330B3Span2p75_3 : tree_adv330B3Span2p75_3.Valid model_adv330B3Span2p75_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv330B3Span2p75_3_0_valid,⟨leaf_adv330B3Span2p75_3_1_valid,⟨leaf_adv330B3Span2p75_3_2_valid,leaf_adv330B3Span2p75_3_3_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B3Span2p75_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p75_3.orders model_adv330B3Span2p75_3.signs := by
    simpa only [model_adv330B3Span2p75_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p75_3.orders model_adv330B3Span2p75_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p75_3.orders model_adv330B3Span2p75_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p75_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p75_3_0_valid
    · exact cap_adv330B3Span2p75_3_1_valid
    · exact cap_adv330B3Span2p75_0_1_valid
    · exact cap_adv330B3Span2p75_3_3_valid
  have hExtra : model_adv330B3Span2p75_3.extra.eval (chartPoint p X)≤model_adv330B3Span2p75_3.extra.bound := by
    simp only [model_adv330B3Span2p75_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p75_3.signs i (model_adv330B3Span2p75_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p75_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p75_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p75_3 valid_adv330B3Span2p75_3
private def cap_adv330B3Span2p75_4_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p75_4_1_valid : cap_adv330B3Span2p75_4_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p75_4_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p75_4_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9791358212597/10000000000000:ℚ),(5111709/100000000:ℚ),(9313609/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p75_4_2_valid : cap_adv330B3Span2p75_4_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p75_4_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p75_4_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p75_4_5_valid : cap_adv330B3Span2p75_4_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p75_4_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B3Span2p75_4 : ChartReplay 64 31 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 5181277697233561645280882867238003524709411279039412377081203467951356181639210263188384537109319600267729160329949267936346752787512832574036393761393992588314848304409461234516244743620229143002801815078598542688660159423084230979118852634543205234802754265051653726872316949927178071142435437673730696958155286987316226936292008541387535328396249666191910650989605909866395826620006782593303529924158952486926294150891628171437796094248797329497476376609750853870808577311854955611044293649387165091359953744388734684630354955726624396598424392338157093147389492223828464776136258822724369410054247750098699410115257528433727954518076197325404835398223789694456740630078377710901488740686814219767498366986252021993143412451170919550596817487220488260703390522959544584199291990456407728739831688110 j.val
  caps := ![cap_adv330B3Span2p75_0_0,cap_adv330B3Span2p75_4_1,cap_adv330B3Span2p75_4_2,cap_adv330B3Span2p75_0_1,cap_adv330B3Span2p75_0_3,cap_adv330B3Span2p75_4_5,cap_adv330B3Span2p75_0_4,cap_adv330B3Span2p75_3_1]
  extra := asRow 0 0

private def leaf_adv330B3Span2p75_4_0 : ReplayLeaf 31 8 := (decodeReplayLeaf 16 3928725210437894351501321476066409956283767750946585402207674670211736909081216859976525490410755393126504112467428030322089726792095871332105632371410240705115719038209867830163625180732277362218777854582235311416926098086939010741484266896457984 (-2262488380807274787351/500000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_4_1 : ReplayLeaf 31 8 := (decodeReplayLeaf 16 3863584778363669430041283020536874611273219875341979780833683800590288995908347278225109295885849256145248259066196829475582739254812624956117216146339919990160678738867386215233781725730533014051126933158820312240216271884601791687999911527153920 (-2224975087179997503/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_4_2 : ReplayLeaf 31 8 := (decodeReplayLeaf 16 3512410412154972682449005163562886481409924739770396418858546260256125527091218236401018581360037425163514998427313077055043501795243877925160617794436240995084051643047301012242715086223971394423933731466452055251569710002844725085158995227803904 (-2022739497310877547/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_4_3 : ReplayLeaf 31 8 := (decodeReplayLeaf 16 3273103474754574016832953688339673231377977854386810638899679882692755945798050514278167341544895095273566103718445986770059317030730812630008999634620091331618172058413353878974281665960529611003784331602364299550005827091300006614719302767063170 (-1884926634031023213/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_4_4 : ReplayLeaf 31 8 := (decodeReplayLeaf 16 3645801436191597372941375724640307578972811538456888159056503155660655759477214326399832853952766513313388653968762873763650584126775997921379902765505173188931179759995363097312390810273391973205320951805042164690753858972471461242291584320712834 (-524889311998164009/125000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_4_5 : ReplayLeaf 31 8 := (decodeReplayLeaf 16 3736082288291495583697594787293953983587013573723430005612669245013754499818033180951125590306273418001682547994619289265320378064326038700157506999913515352582264951195841845705061113326568913804737646016003234220937570749882770140515361690337408 (-2151548479423215543/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_4_6 : ReplayLeaf 31 8 := (decodeReplayLeaf 16 3887463432939508188086340863700566439416261402179559337961996841882245783483055918703530297111604648579233456436637464875513048331909935428900272405716021571108034535606716409938779602389741856009087877400507810448714395519447431227095858369663108 (-279840798824076219/62500000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_4_7 : ReplayLeaf 31 8 := (decodeReplayLeaf 16 3915869174423576294698671993341980218292094536747774191395267835683724460459875165221975870234624719251603067032637135685787849221457879246490259909664462524049815003231575770743061746662468281989704084815263440818042157368775665560855512250888326 (-140942801149094301/31250000000000000:ℚ) true)

private def tree_adv330B3Span2p75_4 : ChartTree 31 8 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 0 true
          (.split 1 true
            (.split 1 false
              (.split 2 true
                (.leaf leaf_adv330B3Span2p75_4_0)
                (.leaf leaf_adv330B3Span2p75_4_1))
              (.leaf leaf_adv330B3Span2p75_4_2))
            (.leaf leaf_adv330B3Span2p75_4_3))
          (.leaf leaf_adv330B3Span2p75_4_4))
        (.leaf leaf_adv330B3Span2p75_4_5))
      (.leaf leaf_adv330B3Span2p75_4_6))
    (.leaf leaf_adv330B3Span2p75_4_7)

private theorem support_adv330B3Span2p75_4 : ∀ j, ((model_adv330B3Span2p75_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p75_4_0_valid : leaf_adv330B3Span2p75_4_0.Valid model_adv330B3Span2p75_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false) leaf_adv330B3Span2p75_4_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_4_1_valid : leaf_adv330B3Span2p75_4_1.Valid model_adv330B3Span2p75_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv330B3Span2p75_4_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_4_2_valid : leaf_adv330B3Span2p75_4_2.Valid model_adv330B3Span2p75_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv330B3Span2p75_4_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_4_3_valid : leaf_adv330B3Span2p75_4_3.Valid model_adv330B3Span2p75_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_adv330B3Span2p75_4_3 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_4_4_valid : leaf_adv330B3Span2p75_4_4.Valid model_adv330B3Span2p75_4 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_adv330B3Span2p75_4_4 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_4_5_valid : leaf_adv330B3Span2p75_4_5.Valid model_adv330B3Span2p75_4 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv330B3Span2p75_4_5 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_4_6_valid : leaf_adv330B3Span2p75_4_6.Valid model_adv330B3Span2p75_4 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_4) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv330B3Span2p75_4_6 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_4_7_valid : leaf_adv330B3Span2p75_4_7.Valid model_adv330B3Span2p75_4 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_4) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B3Span2p75_4_7 (by decide +kernel)

private theorem valid_adv330B3Span2p75_4 : tree_adv330B3Span2p75_4.Valid model_adv330B3Span2p75_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv330B3Span2p75_4_0_valid,leaf_adv330B3Span2p75_4_1_valid⟩,leaf_adv330B3Span2p75_4_2_valid⟩,leaf_adv330B3Span2p75_4_3_valid⟩,leaf_adv330B3Span2p75_4_4_valid⟩,leaf_adv330B3Span2p75_4_5_valid⟩,leaf_adv330B3Span2p75_4_6_valid⟩,leaf_adv330B3Span2p75_4_7_valid⟩

theorem middlePrimal_replay_adv330B3Span2p75_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p75_4.orders model_adv330B3Span2p75_4.signs := by
    simpa only [model_adv330B3Span2p75_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p75_4.orders model_adv330B3Span2p75_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p75_4.orders model_adv330B3Span2p75_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p75_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p75_0_0_valid
    · exact cap_adv330B3Span2p75_4_1_valid
    · exact cap_adv330B3Span2p75_4_2_valid
    · exact cap_adv330B3Span2p75_0_1_valid
    · exact cap_adv330B3Span2p75_0_3_valid
    · exact cap_adv330B3Span2p75_4_5_valid
    · exact cap_adv330B3Span2p75_0_4_valid
    · exact cap_adv330B3Span2p75_3_1_valid
  have hExtra : model_adv330B3Span2p75_4.extra.eval (chartPoint p X)≤model_adv330B3Span2p75_4.extra.bound := by
    simp only [model_adv330B3Span2p75_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p75_4.signs i (model_adv330B3Span2p75_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p75_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p75_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p75_4 valid_adv330B3Span2p75_4

private def model_adv330B3Span2p75_5 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 143259297791516063898192481659283863946567343672048271699338986448100710527018181494021339298849057897516362542012322140002912957127416569748835826954325928 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B3Span2p75_5_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3926213530892002814207670469206878140866869877279137444955498649010539993232302707379811942283809307395044870152147899971195620457352280407619475315326280608125548957327838025144115281210029025986912259288879578576845119459943138393419155311538210 (-1130520972863631951/250000000000000000:ℚ) true)

private def tree_adv330B3Span2p75_5 : ChartTree 6 0 :=
  .leaf leaf_adv330B3Span2p75_5_0

private theorem support_adv330B3Span2p75_5 : ∀ j, ((model_adv330B3Span2p75_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p75_5_0_valid : leaf_adv330B3Span2p75_5_0.Valid model_adv330B3Span2p75_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B3Span2p75_5_0 (by decide +kernel)

private theorem valid_adv330B3Span2p75_5 : tree_adv330B3Span2p75_5.Valid model_adv330B3Span2p75_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B3Span2p75_5_0_valid

theorem middlePrimal_replay_adv330B3Span2p75_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p75_5.orders model_adv330B3Span2p75_5.signs := by
    simpa only [model_adv330B3Span2p75_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p75_5.orders model_adv330B3Span2p75_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p75_5.orders model_adv330B3Span2p75_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p75_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B3Span2p75_5.extra.eval (chartPoint p X)≤model_adv330B3Span2p75_5.extra.bound := by
    simp only [model_adv330B3Span2p75_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p75_5.signs i (model_adv330B3Span2p75_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p75_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p75_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p75_5 valid_adv330B3Span2p75_5
private def model_adv330B3Span2p75_6 : ChartReplay 64 11 3 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 113443451717311157463972935774495377042118970236065000601434503035722427004677303766060383344243419034820169235221319286531542690668070073710097451777873268191530221243632258290584726134151324324312911395191504486116841068771733791570671825415122087647684255139200248648908741853853786 j.val
  caps := ![cap_adv330B3Span2p75_3_0,cap_adv330B3Span2p75_0_4,cap_adv330B3Span2p75_3_1]
  extra := asRow 0 0

private def leaf_adv330B3Span2p75_6_0 : ReplayLeaf 11 3 := (decodeReplayLeaf 16 3920997033804049952385321743338034133064088234878077264682601541199725427920965216811987974811082739538337120841530523923530180496521822828255087005581697030396546594801876662763551297273613706290773455797947362178746889728431445611378036943323392 (-1129018927803036789/250000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_6_1 : ReplayLeaf 11 3 := (decodeReplayLeaf 16 3711589238698301430166846515245281587580972153137855132718669097986546248132281152955777602170769180884128311515182994041545129527396878435647448104171111475054446756272492283194246447648326952677950726273899253151939477646799194662001376577044608 (-1068721668212624313/250000000000000000:ℚ) true)

private def tree_adv330B3Span2p75_6 : ChartTree 11 3 :=
  .split 0 false
    (.leaf leaf_adv330B3Span2p75_6_0)
    (.leaf leaf_adv330B3Span2p75_6_1)

private theorem support_adv330B3Span2p75_6 : ∀ j, ((model_adv330B3Span2p75_6.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p75_6_0_valid : leaf_adv330B3Span2p75_6_0.Valid model_adv330B3Span2p75_6 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_6) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_adv330B3Span2p75_6_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_6_1_valid : leaf_adv330B3Span2p75_6_1.Valid model_adv330B3Span2p75_6 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_6) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_adv330B3Span2p75_6_1 (by decide +kernel)

private theorem valid_adv330B3Span2p75_6 : tree_adv330B3Span2p75_6.Valid model_adv330B3Span2p75_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv330B3Span2p75_6_0_valid,leaf_adv330B3Span2p75_6_1_valid⟩

theorem middlePrimal_replay_adv330B3Span2p75_6 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p75_6.orders model_adv330B3Span2p75_6.signs := by
    simpa only [model_adv330B3Span2p75_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p75_6.orders model_adv330B3Span2p75_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p75_6.orders model_adv330B3Span2p75_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p75_6.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p75_3_0_valid
    · exact cap_adv330B3Span2p75_0_4_valid
    · exact cap_adv330B3Span2p75_3_1_valid
  have hExtra : model_adv330B3Span2p75_6.extra.eval (chartPoint p X)≤model_adv330B3Span2p75_6.extra.bound := by
    simp only [model_adv330B3Span2p75_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p75_6.signs i (model_adv330B3Span2p75_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p75_6 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p75_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p75_6 valid_adv330B3Span2p75_6
private def model_adv330B3Span2p75_7 : ChartReplay 64 18 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 5534566050169005541165357782505718187935933448548724139021786259196467123111014847387289990155364438502503398058023396141658914138367048969255781547812333067541007530727465731981706369245996188528007565915186846764008246278926567579173538443040873959980215654286079186509741679438060534812144103773448255767341414563989686455614357965703780013739294910261338444022964805421065241491431172031087415456567415424398996464681789519944150700908304381413512489585729785768 j.val
  caps := ![cap_adv330B3Span2p75_0_4,cap_adv330B3Span2p75_3_0,cap_adv330B3Span2p75_0_0,cap_adv330B3Span2p75_0_1,cap_adv330B3Span2p75_0_3,cap_adv330B3Span2p75_3_1]
  extra := asRow 0 0

private def leaf_adv330B3Span2p75_7_0 : ReplayLeaf 18 6 := (decodeReplayLeaf 16 3930348845905368970122589324491543179379808714764672577071584498925155883864141829967974310490431208281679756551700313270966867519020571330401169784402211117460747120485904545488788546237745016920403317127262445736719621590105598114383696253288576 (-14146396243700631/3125000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_7_1 : ReplayLeaf 18 6 := (decodeReplayLeaf 16 3782731769357784572879437545744604177467875004445996005257828535637613313400239659617584344217272801561439375085246674621060957240949337579807857408582055595474029975106270356181537610553595284945358452925571460026507032733421191918342199003476096 (-2178413148748177401/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_7_2 : ReplayLeaf 18 6 := (decodeReplayLeaf 16 3599918490268842509349588190321031342613613019119129550808606186684295065726305725903646659204362080122544494348231820357310294083724186298891162600652388375287117883288688364703939913100859568221704396318279561589565994574728075651273571385405570 (-41462679978354741/10000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_7_3 : ReplayLeaf 18 6 := (decodeReplayLeaf 16 3759841726062414650353430919113427148817734565757523856366967041127378253231866754312521336849200725630479735749502736396113320353336574505343415972845893940810485469749178699111274928180857204413809827084084074312840350700582443117217829101654146 (-1082615575482792849/250000000000000000:ℚ) true)

private def tree_adv330B3Span2p75_7 : ChartTree 18 6 :=
  .split 1 false
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv330B3Span2p75_7_0)
        (.leaf leaf_adv330B3Span2p75_7_1))
      (.leaf leaf_adv330B3Span2p75_7_2))
    (.leaf leaf_adv330B3Span2p75_7_3)

private theorem support_adv330B3Span2p75_7 : ∀ j, ((model_adv330B3Span2p75_7.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p75_7_0_valid : leaf_adv330B3Span2p75_7_0.Valid model_adv330B3Span2p75_7 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv330B3Span2p75_7_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_7_1_valid : leaf_adv330B3Span2p75_7_1.Valid model_adv330B3Span2p75_7 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B3Span2p75_7_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_7_2_valid : leaf_adv330B3Span2p75_7_2.Valid model_adv330B3Span2p75_7 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_7) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) leaf_adv330B3Span2p75_7_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_7_3_valid : leaf_adv330B3Span2p75_7_3.Valid model_adv330B3Span2p75_7 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_7) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv330B3Span2p75_7_3 (by decide +kernel)

private theorem valid_adv330B3Span2p75_7 : tree_adv330B3Span2p75_7.Valid model_adv330B3Span2p75_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv330B3Span2p75_7_0_valid,leaf_adv330B3Span2p75_7_1_valid⟩,leaf_adv330B3Span2p75_7_2_valid⟩,leaf_adv330B3Span2p75_7_3_valid⟩

theorem middlePrimal_replay_adv330B3Span2p75_7 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p75_7.orders model_adv330B3Span2p75_7.signs := by
    simpa only [model_adv330B3Span2p75_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p75_7.orders model_adv330B3Span2p75_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p75_7.orders model_adv330B3Span2p75_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p75_7.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p75_0_4_valid
    · exact cap_adv330B3Span2p75_3_0_valid
    · exact cap_adv330B3Span2p75_0_0_valid
    · exact cap_adv330B3Span2p75_0_1_valid
    · exact cap_adv330B3Span2p75_0_3_valid
    · exact cap_adv330B3Span2p75_3_1_valid
  have hExtra : model_adv330B3Span2p75_7.extra.eval (chartPoint p X)≤model_adv330B3Span2p75_7.extra.bound := by
    simp only [model_adv330B3Span2p75_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p75_7.signs i (model_adv330B3Span2p75_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p75_7 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p75_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p75_7 valid_adv330B3Span2p75_7
private def cap_adv330B3Span2p75_8_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p75_8_1_valid : cap_adv330B3Span2p75_8_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p75_8_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p75_8_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9791358212597/10000000000000:ℚ),(9313609/100000000:ℚ),(5111709/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p75_8_2_valid : cap_adv330B3Span2p75_8_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p75_8_2) (p:=(69/20:ℚ)) (caps:=![⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B3Span2p75_8 : ChartReplay 64 36 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 59409680930325922007078551015543092101923941757705552189226008237555557952756369051613429169057891745596934488058011528364209731924195338900289495564304994479907172494281094207123847964932442831118052354635225362519476152600299069448685103089136298211249628896806801515027856215118435379531221102534596522317715802295719761069585322370524846308264152043346315825214869009891428015218199622533163819488080725555735383119233489843182051025990247128466538106051142225096743617279496625541358622563801566167644329465202607948519674320364184139615760090714552552633009844459671812039840958178975059543950273521606738643573592448692040805953055987654924076983170469899521348947461891514105848184732425808262957895685267092197930491360065444961551024351405619364319370990185690848878876156144842278116553927395530264980608925378009648102471547601893019193452507240069999096200539415224443369258632802557039962562223133673326478973799036215 j.val
  caps := ![cap_adv330B3Span2p75_0_0,cap_adv330B3Span2p75_8_1,cap_adv330B3Span2p75_8_2,cap_adv330B3Span2p75_0_1,cap_adv330B3Span2p75_0_3,cap_adv330B3Span2p75_0_4,cap_adv330B3Span2p75_4_5,cap_adv330B3Span2p75_3_1]
  extra := asRow 0 0

private def leaf_adv330B3Span2p75_8_0 : ReplayLeaf 36 8 := (decodeReplayLeaf 16 3926074909123207471845245872327113964319369189440694379349621062003141180943392464229891613671652176524958578013203709629383800468590392759483052581172258718532013264463036914473251873756032323394804931469431600411454387260762805154572931019645058 (-45219242061440500929/10000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_8_1 : ReplayLeaf 36 8 := (decodeReplayLeaf 16 3882322524046414708954684328835602099734295837130240920684346829134632555734288540363253642748738948218105950297633026725091554353691925209387791876878932688239279072729018316893841715191852669957145396618800588114870080802410600047783991410286720 (-279470732977368507/62500000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_8_2 : ReplayLeaf 36 8 := (decodeReplayLeaf 16 3550316667671600523140096353265841221889655556886317304488972567096007348935515378284703217887699103910374847715877288184492715407622531292339310927827030459200236094575294950292425091466941102524813699712885556875204781620220748670485191615959168 (-10222845449379387/2500000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_8_3 : ReplayLeaf 36 8 := (decodeReplayLeaf 16 3305325690765004238137943641152573479671567552584283024778758652675052966736714619560922481006596320636269796396045005487153303676042508416606485938486037904470378170790971187490702561237790598562876157019544880172541530188971513901056978260607106 (-1903482849347017053/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_8_4 : ReplayLeaf 36 8 := (decodeReplayLeaf 16 3633761893335198246559355339243575367046609441817712417047708083152814856517992008463445134791174183188951553100529830340774083514942867425615617995705787984831936319986559310089560668477420552094963330472023157448497412222023507010500086230798464 (-2092623832440397797/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_8_5 : ReplayLeaf 36 8 := (decodeReplayLeaf 16 3722167392422780309590734660406708405636978543143217774505539484374116227855507773190488602970488567688379637782846659159237091894780021942139696382842521271681983315290774959634667948027173856190053413046664751011176311476176907177284397215891584 (-16746368311020477/3906250000000000:ℚ) true)
private def leaf_adv330B3Span2p75_8_6 : ReplayLeaf 36 8 := (decodeReplayLeaf 16 3819717526319498507868309935262036875229456627899727100263333514707405908581509371675208456986616221854233420506506231441913878748328329886680957792530491301083674537622802022635187675484067254339044824047577827469419851752070145119029566708785282 (-2199712639173052941/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_8_7 : ReplayLeaf 36 8 := (decodeReplayLeaf 16 3921575458009170147746376416479483593748540132255963818330748597227110395034371157554081377059797312916434243723455287254153733738202048681988523952925346402009336525828891885647972423421391313038801702587195487504143225531489350525611196191498370 (-1129185476004298077/250000000000000000:ℚ) true)

private def tree_adv330B3Span2p75_8 : ChartTree 36 8 :=
  .split 2 true
    (.split 2 false
      (.split 1 false
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.leaf leaf_adv330B3Span2p75_8_0)
                (.leaf leaf_adv330B3Span2p75_8_1))
              (.leaf leaf_adv330B3Span2p75_8_2))
            (.leaf leaf_adv330B3Span2p75_8_3))
          (.leaf leaf_adv330B3Span2p75_8_4))
        (.leaf leaf_adv330B3Span2p75_8_5))
      (.leaf leaf_adv330B3Span2p75_8_6))
    (.leaf leaf_adv330B3Span2p75_8_7)

private theorem support_adv330B3Span2p75_8 : ∀ j, ((model_adv330B3Span2p75_8.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p75_8_0_valid : leaf_adv330B3Span2p75_8_0.Valid model_adv330B3Span2p75_8 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_8) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false) leaf_adv330B3Span2p75_8_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_8_1_valid : leaf_adv330B3Span2p75_8_1.Valid model_adv330B3Span2p75_8 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_8) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv330B3Span2p75_8_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_8_2_valid : leaf_adv330B3Span2p75_8_2.Valid model_adv330B3Span2p75_8 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_8) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv330B3Span2p75_8_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_8_3_valid : leaf_adv330B3Span2p75_8_3.Valid model_adv330B3Span2p75_8 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B3Span2p75_8_3 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_8_4_valid : leaf_adv330B3Span2p75_8_4.Valid model_adv330B3Span2p75_8 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_adv330B3Span2p75_8_4 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_8_5_valid : leaf_adv330B3Span2p75_8_5.Valid model_adv330B3Span2p75_8 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B3Span2p75_8_5 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_8_6_valid : leaf_adv330B3Span2p75_8_6.Valid model_adv330B3Span2p75_8 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_8) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv330B3Span2p75_8_6 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_8_7_valid : leaf_adv330B3Span2p75_8_7.Valid model_adv330B3Span2p75_8 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_8) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B3Span2p75_8_7 (by decide +kernel)

private theorem valid_adv330B3Span2p75_8 : tree_adv330B3Span2p75_8.Valid model_adv330B3Span2p75_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv330B3Span2p75_8_0_valid,leaf_adv330B3Span2p75_8_1_valid⟩,leaf_adv330B3Span2p75_8_2_valid⟩,leaf_adv330B3Span2p75_8_3_valid⟩,leaf_adv330B3Span2p75_8_4_valid⟩,leaf_adv330B3Span2p75_8_5_valid⟩,leaf_adv330B3Span2p75_8_6_valid⟩,leaf_adv330B3Span2p75_8_7_valid⟩

theorem middlePrimal_replay_adv330B3Span2p75_8 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p75_8.orders model_adv330B3Span2p75_8.signs := by
    simpa only [model_adv330B3Span2p75_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p75_8.orders model_adv330B3Span2p75_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p75_8.orders model_adv330B3Span2p75_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p75_8.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p75_0_0_valid
    · exact cap_adv330B3Span2p75_8_1_valid
    · exact cap_adv330B3Span2p75_8_2_valid
    · exact cap_adv330B3Span2p75_0_1_valid
    · exact cap_adv330B3Span2p75_0_3_valid
    · exact cap_adv330B3Span2p75_0_4_valid
    · exact cap_adv330B3Span2p75_4_5_valid
    · exact cap_adv330B3Span2p75_3_1_valid
  have hExtra : model_adv330B3Span2p75_8.extra.eval (chartPoint p X)≤model_adv330B3Span2p75_8.extra.bound := by
    simp only [model_adv330B3Span2p75_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p75_8.signs i (model_adv330B3Span2p75_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p75_8 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p75_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p75_8 valid_adv330B3Span2p75_8

private def model_adv330B3Span2p75_9 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 251266009661847722504357870542963862515079195184318375441994301221531538608040 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B3Span2p75_9_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3916348490054803051612309318525246621716632605178738269036855636544112971322896690751687850391274489249459373020539584417936913508850047039875043050481468989936046042373050502594272903372629633043080971638821632454618616665803091660929394062749730 (-1127680403381276241/250000000000000000:ℚ) true)

private def tree_adv330B3Span2p75_9 : ChartTree 3 0 :=
  .leaf leaf_adv330B3Span2p75_9_0

private theorem support_adv330B3Span2p75_9 : ∀ j, ((model_adv330B3Span2p75_9.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p75_9_0_valid : leaf_adv330B3Span2p75_9_0.Valid model_adv330B3Span2p75_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_9) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B3Span2p75_9_0 (by decide +kernel)

private theorem valid_adv330B3Span2p75_9 : tree_adv330B3Span2p75_9.Valid model_adv330B3Span2p75_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B3Span2p75_9_0_valid

theorem middlePrimal_replay_adv330B3Span2p75_9 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p75_9.orders model_adv330B3Span2p75_9.signs := by
    simpa only [model_adv330B3Span2p75_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p75_9.orders model_adv330B3Span2p75_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p75_9.orders model_adv330B3Span2p75_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p75_9.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B3Span2p75_9.extra.eval (chartPoint p X)≤model_adv330B3Span2p75_9.extra.bound := by
    simp only [model_adv330B3Span2p75_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p75_9.signs i (model_adv330B3Span2p75_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p75_9 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p75_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p75_9 valid_adv330B3Span2p75_9
private def model_adv330B3Span2p75_10 : ChartReplay 64 10 3 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1653895303273220974515540849284174694046343102307933248927062033650687150685661116236464100534184609546765298831902457337820047933082435505970413190637154778211475655313824786673645639256388936603292552371796031856309647529727207171486837640501417678512508840 j.val
  caps := ![cap_adv330B3Span2p75_0_4,cap_adv330B3Span2p75_3_0,cap_adv330B3Span2p75_3_1]
  extra := asRow 0 0

private def leaf_adv330B3Span2p75_10_0 : ReplayLeaf 10 3 := (decodeReplayLeaf 16 3907900845082422109111948633628434841939355743416565921887567629093747095796514218849978244462573247326906135495218605596085028331161331770320207367113295501899697604065171606764349144846511773045966726069464431161511143536777447275541328889323650 (-9001983862642655007/2000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p75_10_1 : ReplayLeaf 10 3 := (decodeReplayLeaf 16 3456789378138556159772342881222857956786701433288826678433427303924747330440096874747394540871503353720992616243293106981522556981925631107355026880671254861261302206759983551810362628344075718161307647058821105429958724049196964608410329104564352 (-1128655287667683651/250000000000000000:ℚ) true)

private def tree_adv330B3Span2p75_10 : ChartTree 10 3 :=
  .split 2 false
    (.leaf leaf_adv330B3Span2p75_10_0)
    (.leaf leaf_adv330B3Span2p75_10_1)

private theorem support_adv330B3Span2p75_10 : ∀ j, ((model_adv330B3Span2p75_10.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p75_10_0_valid : leaf_adv330B3Span2p75_10_0.Valid model_adv330B3Span2p75_10 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_10) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv330B3Span2p75_10_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p75_10_1_valid : leaf_adv330B3Span2p75_10_1.Valid model_adv330B3Span2p75_10 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p75_10) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv330B3Span2p75_10_1 (by decide +kernel)

private theorem valid_adv330B3Span2p75_10 : tree_adv330B3Span2p75_10.Valid model_adv330B3Span2p75_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv330B3Span2p75_10_0_valid,leaf_adv330B3Span2p75_10_1_valid⟩

theorem middlePrimal_replay_adv330B3Span2p75_10 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p75_10.orders model_adv330B3Span2p75_10.signs := by
    simpa only [model_adv330B3Span2p75_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p75_10.orders model_adv330B3Span2p75_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p75_10.orders model_adv330B3Span2p75_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p75_10.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p75_0_4_valid
    · exact cap_adv330B3Span2p75_3_0_valid
    · exact cap_adv330B3Span2p75_3_1_valid
  have hExtra : model_adv330B3Span2p75_10.extra.eval (chartPoint p X)≤model_adv330B3Span2p75_10.extra.bound := by
    simp only [model_adv330B3Span2p75_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p75_10.signs i (model_adv330B3Span2p75_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p75_10 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p75_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p75_10 valid_adv330B3Span2p75_10
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 11) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 11 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 11 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B3Span2p75_0 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p75_1 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p75_2 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p75_3 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p75_4 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p75_5 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p75_6 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p75_7 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p75_8 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p75_9 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p75_10 p ha hb X h

#print axioms solution
