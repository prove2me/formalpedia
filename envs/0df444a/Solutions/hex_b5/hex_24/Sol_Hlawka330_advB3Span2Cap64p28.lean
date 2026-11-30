-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p28
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:22:02.205708+00:00
-- url     : https://prove2.me/submissions/d2cf2439-26a1-4009-b64c-7ec074bd1b79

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
private def cap_Hlawka330_advB3Span2Cap64p28_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p28_0_0_valid : cap_Hlawka330_advB3Span2Cap64p28_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p28_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p28_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p28_0_1_valid : cap_Hlawka330_advB3Span2Cap64p28_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p28_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p28_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p28_0_2_valid : cap_Hlawka330_advB3Span2Cap64p28_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p28_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p28_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p28_0_3_valid : cap_Hlawka330_advB3Span2Cap64p28_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p28_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p28_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p28_0_4_valid : cap_Hlawka330_advB3Span2Cap64p28_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p28_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p28_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p28_0_5_valid : cap_Hlawka330_advB3Span2Cap64p28_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p28_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p28_0 : ChartReplay 64 19 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 124873456782606221248705653506834487182218357651109691071385674155605268266340823519893815589239610704496954369274382318501506868798467054658544518985361769157863442991429941116324012444804736740821240380326370669283376885214478411279794164415161301490131627856284899530575457693769999951714605891576321414939333227977860697050329228923689083753322269068315848299161541220110224851485535572632320507005938538396652715643597450849993982852983765832482751015039923745746686097134886471765675044 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p28_0_0,cap_Hlawka330_advB3Span2Cap64p28_0_1,cap_Hlawka330_advB3Span2Cap64p28_0_2,cap_Hlawka330_advB3Span2Cap64p28_0_3,cap_Hlawka330_advB3Span2Cap64p28_0_4,cap_Hlawka330_advB3Span2Cap64p28_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p28_0_0 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 2757385225266563666195843814925991457316490959661138437982516169678765599951168026834923235930479256737114257972619311731414342674077121977556245133806151892690245081934912366996296863190559026997956620496335113240377220925230097144568525068984450 (-563096045888628806049/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_0_1 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3757084684422938681944272484699343893047336647173330209330113931219446423047128553112111080170626333621769451839453679958004560231892786323102396548900881135785198071251386876955976928542191497092765803089304761016118127887393765280223477230243970 (-135227712836260137/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_0_2 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3559232376000851245288917095881937523256902090061052754651164711413398311028777444211473266661051298567720558971238498002295165106413504185962335942722462354933398841614652401239033224333817681785537459341851471336178571558172794833219334653837571 (-526361759166677871171/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_0_3 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3919814711494919341046914315840261344042002191259380601707868780595530252525238654001585489069638816648626412606053497339211638385234981692039388025840551759592157972856193082932947748245700767350865696216484969383066724284419218056704540822331522 (-282169618305595597221/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p28_0 : ChartTree 19 6 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p28_0_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p28_0_1))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p28_0_2))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p28_0_3)

private theorem support_Hlawka330_advB3Span2Cap64p28_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p28_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p28_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p28_0_0.Valid model_Hlawka330_advB3Span2Cap64p28_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p28_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p28_0_1.Valid model_Hlawka330_advB3Span2Cap64p28_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p28_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p28_0_2.Valid model_Hlawka330_advB3Span2Cap64p28_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p28_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p28_0_3.Valid model_Hlawka330_advB3Span2Cap64p28_0 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p28_0_3 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p28_0 : tree_Hlawka330_advB3Span2Cap64p28_0.Valid model_Hlawka330_advB3Span2Cap64p28_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p28_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p28_0_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p28_0_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p28_0_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p28_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p28_0.orders model_Hlawka330_advB3Span2Cap64p28_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p28_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p28_0.orders model_Hlawka330_advB3Span2Cap64p28_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p28_0.orders model_Hlawka330_advB3Span2Cap64p28_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p28_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p28_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p28_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p28_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p28_0.signs i (model_Hlawka330_advB3Span2Cap64p28_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p28_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p28_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p28_0 valid_Hlawka330_advB3Span2Cap64p28_0
private def cap_Hlawka330_advB3Span2Cap64p28_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p28_1_1_valid : cap_Hlawka330_advB3Span2Cap64p28_1_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p28_1_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p28_1_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p28_1_5_valid : cap_Hlawka330_advB3Span2Cap64p28_1_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p28_1_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p28_1_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p28_1_7_valid : cap_Hlawka330_advB3Span2Cap64p28_1_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p28_1_7) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p28_1 : ChartReplay 64 21 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1182741723527638888938152844508278990332639744933071858537522861254404457436890279147811471130932180082344858151165792315466462112788904824602094652323425803411188370443903665633829721667183294850201816650707722556546673591667272821280548015328421489393185748008878801042503166977892940855555432946105107638639659725754624275347779804601037351080795103387474524910135919779603288437715661787316224771219169170521349963934654699372414445504121850934332830912764555879649699752681193259761909733086984808629939480892432540006612221921008926765173 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p28_0_0,cap_Hlawka330_advB3Span2Cap64p28_1_1,cap_Hlawka330_advB3Span2Cap64p28_0_1,cap_Hlawka330_advB3Span2Cap64p28_0_3,cap_Hlawka330_advB3Span2Cap64p28_0_4,cap_Hlawka330_advB3Span2Cap64p28_1_5,cap_Hlawka330_advB3Span2Cap64p28_0_2,cap_Hlawka330_advB3Span2Cap64p28_1_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p28_1_0 : ReplayLeaf 21 8 := (decodeReplayLeaf 16 1585092261016890794824698723728147915743628075915927382060652539744079151064701309326257902823823549371221749943945209926887415796432012799439882442160361062596780929558117855068807800527961073428676556728645896475976006493153104207943586674172034 (-564679787776179380373/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_1_1 : ReplayLeaf 21 8 := (decodeReplayLeaf 16 2073908354181583150719786190051579962675441649000902168875055259500632587520608947906976888404778582615964399408210304330376413613390606807442014118985172274563651772769952038559179366661419812460971914027406588241278886719982536582261963546939522 (-219135871855077960693/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_1_2 : ReplayLeaf 21 8 := (decodeReplayLeaf 16 2646063922468478313020703793449951632537588383323016452834127671232364663971316864434104846218029037055105802892082085126268396835015936101251571166820533847241858821266801214436972229355861687640149670789751815160133090167033352698203210662248707 (-27219796407087013317/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_1_3 : ReplayLeaf 21 8 := (decodeReplayLeaf 16 2435375113230606538498949834962663791436716972948584300709746735240376164479740690047073208148878736673991140381311732841175140176010854833995064548956202230916717190452340494426521890026934474012510350754977710485881851485748755162159733645201538 (-220179320026078349601/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_1_4 : ReplayLeaf 21 8 := (decodeReplayLeaf 16 2390806808028385159655374369288321453084193967421236562619131405197823102966052934876097998475314898973566551627088618805031710461796178404405209183724956896702748247123427715207705986520918899844526547533791854023360588133865086150090536651952258 (-112624095054882509529/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p28_1 : ChartTree 21 8 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p28_1_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p28_1_1))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p28_1_2))
    (.split 1 true
      (.leaf leaf_Hlawka330_advB3Span2Cap64p28_1_3)
      (.leaf leaf_Hlawka330_advB3Span2Cap64p28_1_4))

private theorem support_Hlawka330_advB3Span2Cap64p28_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p28_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p28_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p28_1_0.Valid model_Hlawka330_advB3Span2Cap64p28_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p28_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p28_1_1.Valid model_Hlawka330_advB3Span2Cap64p28_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p28_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p28_1_2.Valid model_Hlawka330_advB3Span2Cap64p28_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p28_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p28_1_3.Valid model_Hlawka330_advB3Span2Cap64p28_1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p28_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p28_1_4.Valid model_Hlawka330_advB3Span2Cap64p28_1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p28_1_4 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p28_1 : tree_Hlawka330_advB3Span2Cap64p28_1.Valid model_Hlawka330_advB3Span2Cap64p28_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p28_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p28_1_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p28_1_2_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p28_1_3_valid,leaf_Hlawka330_advB3Span2Cap64p28_1_4_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p28_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p28_1.orders model_Hlawka330_advB3Span2Cap64p28_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p28_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p28_1.orders model_Hlawka330_advB3Span2Cap64p28_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p28_1.orders model_Hlawka330_advB3Span2Cap64p28_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p28_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_1_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_1_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_1_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p28_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p28_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p28_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p28_1.signs i (model_Hlawka330_advB3Span2Cap64p28_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p28_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p28_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p28_1 valid_Hlawka330_advB3Span2Cap64p28_1
private def model_Hlawka330_advB3Span2Cap64p28_2 : ChartReplay 64 8 3 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 462432436259238796891165496517742689610533012818760039633328340784593516728006675977956744272306593049186528423548244553587121174078797884449744717094798788829251482408788844685920712303511505185053955012870 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p28_0_2,cap_Hlawka330_advB3Span2Cap64p28_0_4,cap_Hlawka330_advB3Span2Cap64p28_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p28_2_0 : ReplayLeaf 8 3 := (decodeReplayLeaf 16 2847390396644752355481240690344879011708042490587757902928755630353736727530191516285936824486694634348511623787170244004635875598464089686832579891605941103910994911132376967964180886618838877152430068080869789252441554735837572955793809618333826 (-45173840193469641/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_2_1 : ReplayLeaf 8 3 := (decodeReplayLeaf 16 3905120960284127372096919082343654828487510047140925549076544771532577425314124566699889187869900458267291873913424773157538850197545214014010580858788811430485372590985134931256479397855923981118531377678992309098526295575955473099859458014392450 (-56222376960831714669/12500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p28_2 : ChartTree 8 3 :=
  .split 1 false
    (.leaf leaf_Hlawka330_advB3Span2Cap64p28_2_0)
    (.leaf leaf_Hlawka330_advB3Span2Cap64p28_2_1)

private theorem support_Hlawka330_advB3Span2Cap64p28_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p28_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p28_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p28_2_0.Valid model_Hlawka330_advB3Span2Cap64p28_2 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p28_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p28_2_1.Valid model_Hlawka330_advB3Span2Cap64p28_2 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p28_2_1 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p28_2 : tree_Hlawka330_advB3Span2Cap64p28_2.Valid model_Hlawka330_advB3Span2Cap64p28_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB3Span2Cap64p28_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p28_2_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p28_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p28_2.orders model_Hlawka330_advB3Span2Cap64p28_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p28_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p28_2.orders model_Hlawka330_advB3Span2Cap64p28_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p28_2.orders model_Hlawka330_advB3Span2Cap64p28_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p28_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p28_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p28_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p28_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p28_2.signs i (model_Hlawka330_advB3Span2Cap64p28_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p28_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p28_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p28_2 valid_Hlawka330_advB3Span2Cap64p28_2
private def model_Hlawka330_advB3Span2Cap64p28_3 : ChartReplay 64 38 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 246376696258594041926350505621631645328036502701674787034114793432299846852641516443931552987036003742100994607600397950020989756688630817517375299658613597094551455566690943157311608614972697139551084526399575152131157361972995814479933012410573528318701396873171490580011984356065092256167911412111658680621245072952865106055879912309646971994966161188226491412549136809432992922386882714793941744660083332178095826861686564737867104605546999960291364162725938722762346932506081180176875128922618614684991891126658566988417447877942712179477320981632176651727073618046847549987161813446743468671150189923960963589168634962188787714965821031492139951373030026213784203575117465951366820239597240587527918335247239551582740716113956116507516877356624952443212442687611851113974588616833287709574689786490488852273477364298429567100881095697598660505511849343666053578368079496627934336682683693270050001162496439827730013459132351027722324230273365828526929480161885273781291743425056 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p28_0_0,cap_Hlawka330_advB3Span2Cap64p28_0_2,cap_Hlawka330_advB3Span2Cap64p28_1_5,cap_Hlawka330_advB3Span2Cap64p28_0_1,cap_Hlawka330_advB3Span2Cap64p28_0_5,cap_Hlawka330_advB3Span2Cap64p28_0_4,cap_Hlawka330_advB3Span2Cap64p28_1_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p28_3_0 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 417246549830771802873810625757831227004870837521264714015428052338789087196501001031439396557176415723393108286019919680818237894463623469850929819509921987215236604585401257869013297840724872304494187642458834081687640541640875805456443801805056 (-1101250899645540157179/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_3_1 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 927334937429851132913173142517817764469548883345370707862096471154990904526407468078911679262899799662651503282125991546436958850472154391659222184214463547105146074110058113386602215668405080116242929671435110648528358599646066365032167663173890 (-2237130440295160118751/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_3_2 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3247914555342673350588867789925375221344190623588816012485636257042368774845894332575134675571874646587304560567405801628358061399873121840519743449594802526344033981560625857468094009550458775851381021389026694368001449627828810398476444008489090 (-108402172344410818917/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_3_3 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3640170324049961095377523244765114201620203667894434022082702739312672912341235916851383490613271360045067862631059841366244935344030473590790047740174123744218096379281237438584516144746860174764506095706979791390202241467380896844760050676830338 (-1117845798618046317/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_3_4 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2459856207282297943806648874468611837850973222591959656116880065611540044192675324586543714221941566158479345530564171350255971841098932025033301199456761093016210772196624370979496381087487275796788848542574780317679421911901040854735496068165762 (-54792169719833466699/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_3_5 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 1957567390955971057462652056953354816606804154246212997820238034481854540254295536464246457655458901563038725664920810948331123133293168728874985196265628828005125929792381584283297215948787188044266251352626248389695052747517839309632745131958402 (-1118919227833457118189/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_3_6 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2023430859798329622975235220571462937582993775952229032920469816152567285603703009175670186418046112017009154993183856160942237033705483337492542057322574988566136651886591411277956340443463644414201092154429445781386498630192131807783033108574337 (-21942151416497978517/5000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_3_7 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 1612919005263347335327925054558765412758513294681406689903756517513980806474011197849201925581321490729342945031452254416372188036708458954393011542475386484126827849701682209770198651012122260607571764643353519755603607341344327627765018715455750 (-225584803948550131053/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p28_3 : ChartTree 38 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p28_3_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p28_3_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p28_3_2))
      (.split 2 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p28_3_3)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p28_3_4)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p28_3_5))))
    (.split 0 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p28_3_6)
      (.leaf leaf_Hlawka330_advB3Span2Cap64p28_3_7))

private theorem support_Hlawka330_advB3Span2Cap64p28_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p28_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p28_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p28_3_0.Valid model_Hlawka330_advB3Span2Cap64p28_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p28_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_3_1_valid : leaf_Hlawka330_advB3Span2Cap64p28_3_1.Valid model_Hlawka330_advB3Span2Cap64p28_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p28_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_3_2_valid : leaf_Hlawka330_advB3Span2Cap64p28_3_2.Valid model_Hlawka330_advB3Span2Cap64p28_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p28_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_3_3_valid : leaf_Hlawka330_advB3Span2Cap64p28_3_3.Valid model_Hlawka330_advB3Span2Cap64p28_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p28_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_3_4_valid : leaf_Hlawka330_advB3Span2Cap64p28_3_4.Valid model_Hlawka330_advB3Span2Cap64p28_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p28_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_3_5_valid : leaf_Hlawka330_advB3Span2Cap64p28_3_5.Valid model_Hlawka330_advB3Span2Cap64p28_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p28_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_3_6_valid : leaf_Hlawka330_advB3Span2Cap64p28_3_6.Valid model_Hlawka330_advB3Span2Cap64p28_3 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p28_3_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_3_7_valid : leaf_Hlawka330_advB3Span2Cap64p28_3_7.Valid model_Hlawka330_advB3Span2Cap64p28_3 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p28_3_7 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p28_3 : tree_Hlawka330_advB3Span2Cap64p28_3.Valid model_Hlawka330_advB3Span2Cap64p28_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p28_3_0_valid,leaf_Hlawka330_advB3Span2Cap64p28_3_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p28_3_2_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p28_3_3_valid,⟨leaf_Hlawka330_advB3Span2Cap64p28_3_4_valid,leaf_Hlawka330_advB3Span2Cap64p28_3_5_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p28_3_6_valid,leaf_Hlawka330_advB3Span2Cap64p28_3_7_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p28_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p28_3.orders model_Hlawka330_advB3Span2Cap64p28_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p28_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p28_3.orders model_Hlawka330_advB3Span2Cap64p28_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p28_3.orders model_Hlawka330_advB3Span2Cap64p28_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p28_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_1_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_1_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p28_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p28_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p28_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p28_3.signs i (model_Hlawka330_advB3Span2Cap64p28_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p28_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p28_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p28_3 valid_Hlawka330_advB3Span2Cap64p28_3
private def model_Hlawka330_advB3Span2Cap64p28_4 : ChartReplay 64 13 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1326084946569240723893111653813013920490931149905465270436598155390501224060686365648198370325250402679531363976105687362050379607514059602919328509695098008730117801987887872059280285797355282392832537618045709477695110340342469274764953943658813048494357162979637774122937959356050098168671878884648096586481953527388108053624078697472 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p28_1_1,cap_Hlawka330_advB3Span2Cap64p28_0_0,cap_Hlawka330_advB3Span2Cap64p28_0_2,cap_Hlawka330_advB3Span2Cap64p28_1_5,cap_Hlawka330_advB3Span2Cap64p28_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p28_4_0 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 341349282082810890116084272129298599033867610459145047911412007800483076692437165300909474003741375738419475129162541187142289174875355088581198913903023776641618969809414871074504498466104096403594977545086150453901464700819381279687081298890882 (-2258158027527832221381/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_4_1 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 2544035331284415301236709430184967587662946881493667942765733596216325921654642031926775711297509492940041036601127793138001748381813919740011555929281203286660116062270260977868833567441338818417798868950733333286709020702031879305926694489395330 (-2205167467750316993607/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_4_2 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 3027429000321676126365532693139533023567717887595304040559619003277889136637947048769822159400297680631210823261336188606572876407421528111407129400008125566955762548093615530017316223049714331211299130604819356350121365687090355482654621066727554 (-545914676780962371/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_4_3 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 2223036595546951487336004592782552082900411065974627219186086989847892046532024995953932684302303689488422010394975127686049977931835495649103747889567863120940163838980844461283488444771545842646892010013257013105393135550324247871044086413562116 (-22078468614194942277/5000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p28_4 : ChartTree 13 5 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p28_4_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p28_4_1))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p28_4_2))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p28_4_3)

private theorem support_Hlawka330_advB3Span2Cap64p28_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p28_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p28_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p28_4_0.Valid model_Hlawka330_advB3Span2Cap64p28_4 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p28_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_4_1_valid : leaf_Hlawka330_advB3Span2Cap64p28_4_1.Valid model_Hlawka330_advB3Span2Cap64p28_4 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p28_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_4_2_valid : leaf_Hlawka330_advB3Span2Cap64p28_4_2.Valid model_Hlawka330_advB3Span2Cap64p28_4 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p28_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_4_3_valid : leaf_Hlawka330_advB3Span2Cap64p28_4_3.Valid model_Hlawka330_advB3Span2Cap64p28_4 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_4) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p28_4_3 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p28_4 : tree_Hlawka330_advB3Span2Cap64p28_4.Valid model_Hlawka330_advB3Span2Cap64p28_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p28_4_0_valid,leaf_Hlawka330_advB3Span2Cap64p28_4_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p28_4_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p28_4_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p28_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p28_4.orders model_Hlawka330_advB3Span2Cap64p28_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p28_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p28_4.orders model_Hlawka330_advB3Span2Cap64p28_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p28_4.orders model_Hlawka330_advB3Span2Cap64p28_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p28_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p28_1_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_1_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_3_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p28_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p28_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p28_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p28_4.signs i (model_Hlawka330_advB3Span2Cap64p28_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p28_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p28_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p28_4 valid_Hlawka330_advB3Span2Cap64p28_4
private def model_Hlawka330_advB3Span2Cap64p28_5 : ChartReplay 64 143 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 574843219000808727211139915116193878371705423432040622789649573394502979845180040959753439438759192126557315445338321646640684321900799112175352216264604626331727581715376516179080702341103028733443720478682282818422077879595816653156426583723852450843626778990575913807423524576819832946967131603901664069040090016298745278599506045700701376240502172160498723194474257528969357103546074735557396068615069855507824067147342939871260925435131153795335277310503549998410443912112868856294183864570981760354067245017491270404919715536797429858630201490869018660360784284554570049302645403383031092344413092279400466095385675355443309962920413319942838182515724172750852029982927535503237213060874453690227091250810747235388272234197555970904580295228310331332088895433312748859850749807136900514709108471961415604568604033299850701621444737064264158158102218935539613219121715883766419778060369077628505503054768728233111900657617146979325970487107235838017504493577003016438228243282074975983879238863549266605893993486416358651230611352203451546329207789848532669601336879425048907957335661873690344601003392225727687320959747090654373354219840615453281773765830044509840893834034656813455784228776346012296511637743051651102784344532226689499546045700614726225823195487141764630967770712598621523600953614883294641944193097595513825297004561632864853131737829173486547703146043414960936184755426174843396881131714163843956896782460404254570499106182641136320883107639053707257703960801629215879810219119978298586830695889064851495202551027429279543269235840646156388623114618996709434330707021083228743766385173699857317765264075383354022115852130329339571754251222871142005733540374128968826440254268209465500729421761993724610780916128237234435549273814060313610874536739594384747201643164151829915287555634914355282616869698876031926262924317333196153269874892769604783413991162394696730994190364422989112380448015191705449319414526025263075648550142294567797432565573036098020145294100066287465540557309915265069600042807550618466885102598865990084855378332422389772066503689239742620206605983497393601046141073327360214938636301360441009373026312211014043275642872112728359375501923600338921317139451129429694631268389778999417726142378445303438672795182507118428436305292535316568475346826973216183693056786508971787835335097349747916221462456299296178436974658714125210638348782760273095500091114100683024201600867495829964272616390239306576597022998639578812840976429347142915639642824702378282455891587518144913320274152462790557061142034860093476668045656410245004982407567575902841916149214024792373323653587074684883941641902770313821882038871435008337515172850251922851342497712244343075429768181118554430580423153904228279745847313318723217718424314253731828833842897172452923411413473053400639433528519064178641861756735105441554659717894101494293271169319855845397478252814913006576988958120978015642365741037662246584653340484835028757032396539808503241547894775978293776016564886661761093472639780531107679016473977307511521710092512515847620912990906899407103536266539143826294102463959420717865037992978618538546016340147191261546496924221058836956359996364757060103759035274186057877904850389861501734167864424421507810177031639400449946041078336628427221787425620128189603996917385007202245396582668245892088722258172156723077600859072457892234634250322026192556477981364477906487535815398599984831372533932790576960633840701955991504365613956797555261248789166009071201608997004194636385334709021037435611491201005302340747303918849124714063478518687609518019723610883233642160226340221066906429868880375120739125496412673019724603031487674186228564152463386765930899908457541475 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p28_0_0,cap_Hlawka330_advB3Span2Cap64p28_1_1,cap_Hlawka330_advB3Span2Cap64p28_0_1,cap_Hlawka330_advB3Span2Cap64p28_1_5,cap_Hlawka330_advB3Span2Cap64p28_1_7,cap_Hlawka330_advB3Span2Cap64p28_0_3,cap_Hlawka330_advB3Span2Cap64p28_0_4,cap_Hlawka330_advB3Span2Cap64p28_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p28_5_0 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 179450803295086269863894027545875959771551451723785071209663725794635982194840271095653307842071990507916527867456269756803547432912913814411545799805389569724851715318845174759598078931241660598677392455341165762660018340982987709175535310614784 (-221600994348908396397/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_1 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 396545516695375993868983293216614663622807042249176036869696225365416773156813027642412482140373572209431994122186440177266572107184665797143808660633069391927920453148161686253290837912209811318687147364806244554266754207347744462701210071638272 (-54830643641028667137/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_2 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 935848793701795444298251030241623464196392513765390536583476675409952540520127085994973920571486883414926286013813042838202471726762536243920159358569121167841153266993806436666899794094188598999782944572100018545783300392461442426615766166298880 (-2240593457380823452551/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_3 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 1522666466177857560925014113346809707427783099876762843065052983704772332293266850371350862784974961264640092730597035418733718894198162619965376171528407367968187938206206819461684646254069707843128951029723551373752814877595484975457594200957184 (-1130602501662322361499/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_4 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 405698434428690087672996190896179312055788505246734406151983478179134218394650972119810605257806344834863977823353264224410667499356335056262176171850535759460887301279599500688649183767474603501280594976078158333875161075312146995209723203674241 (-28054064276453443377/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_5 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 646601501737028831172107580531301184094743663290183279838134427373265376948774302008832138542549122193602406339686888958001912322017995244930195662567727172110319923629601251399874796567482511785624111210910276113021824278733644334518260161847425 (-281697717868631937633/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_6 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 151357989644598735359658579053805732239834081035862334229867553834812093046244141964589094551794921634788918283686347026255490582417718841243745410515417393907761516421368604936451870724956339151659354538449980801357856194366216805764508345663744 (-219135562217651550621/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_7 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 1047456456463455691122308897023490770344111252358257022464013144726583649231214100920592096757691874404210110377826411348449204044632448974756895436585343443508267066490524955313415949906693857523599337041738051861687058867978537117924401912942848 (-2233103047617637201011/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_8 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 413588987632748308261960219654696549462611975065761881284062792206557282426795526700576131965225119830040515166153425173843444769472979849724562902476071690767918449998947351129009180845697944740463790695230141313534335665972007331977995875631233 (-223909054549680813021/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_9 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 1159326255542508508187095707367572660778027278225491610785716956871413534391010295772090760204747253896593379714598709877925205337410011849307564280223942142267035243892024161287575801709930669498801529459118934609222752397229660305827588444487936 (-1118095830896543132343/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_10 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 1628335298350577466751215350785876192490439665608778584654854797747785221414210259801752087689544941442820100576576039502186839635931430565918883025042363244305355757717965738790705294872690038331028834419801687088323707296108672375933653676253313 (-2197860060897708177/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_11 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 1539912295725108661793685021938802963292724224702115524459996803194467577146831304126977232410574316258012869850786437877909679381287373056860484698229822686957364058472397428295833751893783908389616292115811267672691414276706162509418770560155907 (-9046289334503575797/2000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_12 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 638414091656050458475225226989646386981479095182584147434159532770059036709518438772980313953636135050830616881442480727055556026216964433163472680624138265247540809765307736454341876369122438263160259159868206936569097549202681344347969000800515 (-1110227437561263111/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_13 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 1130916138173968975883756372196586949306207744764698943891976867913581777822625414712510080824760904573870755868684248699698183123111396050089750348270600899004807407945139537372228483707923981504659150932830115638580620629331859946191963950764291 (-1127505560051803294611/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_14 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 834558763256967592055426173804054940021513597129194032342921737341995180129389113822455874248999821065242292294909177272705186252184124245099197984075306933553960530897056912838987959529170296037815265482674914949822713633364842410434717513453698 (-2245970766892366872339/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_15 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 904407620975678788024148318927032466908330956851473692351319195624893577364479155534613118806376254674590457333356820482420892662594289835121217309137071439584121620253002355956879127153904261923738042718523452766523670556460865205752764804722947 (-1112522441295329575137/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_16 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 2126043371090035491579359384218005082753802094281781328272083709841468668232486023532511394733396959882041015410506929978131769674268566823830810551597291158750435884968739865213579116628052465887166880375584812593400699350154901265051597270909188 (-140365323959468151/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_17 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 2196225577436527564299667668434688394611092795948232605227141324378305822287202115770104597803297573477824901321383318688264957423035968699653292343075094981374144226302450518808648373538546494037794101556822629116715776547461861328025398090039556 (-11148520095481528899/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_18 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 2657083936336861335569882169039984540703385984877160150072276938584617762189873536710576360868144172697554172238175839751299004896279181312637065668919031038692835932261397920039180409006811814884057245036956788288128289697912796035445463335227652 (-559033959086776202097/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_19 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 1186754768255120656321912287952642326293405602789355071696161163027888545715466636568514457864563112132110691105442162310582092699021517150476152673049474191952124009918155891944040014207034882009009821873643177568406934764772964123099655972348164 (-2242645923443572964121/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_20 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 1235612351882086287112403173495710103137243656498041369981650737798734227046863719469216503402978208550387235012447838405727625753176884683917333152370299262593736754932157900109183864546299261045640862167315543008262815839930961418370812991484164 (-1131349931172272471691/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_21 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 1402674765050243036292838643539269502235967278045515172950934590502780279353991594956340026871505615696330461911318736711841414139385161073565177550700902099120778651644121628488273391767857259433855968696926455568220598668268940148622510986854659 (-282855018230877043023/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_22 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 1391370422878933197570341082323016595527555052595147455088378759074064111864160601285621317987581382034777741677221462948834372669611450264212833863127947106229584102516926616946732040695638902548236221346985764079195466359320004235874266663137539 (-2222845023217486268973/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_23 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 1028944277206447539631078260777960370510773055503459520647170836913156435733735651556909256440143576152463452717598446386519143499628930174968927942801959496418399947350742757791361816936110413963527812194591326296902675658683705392181039196225795 (-557638692608423309487/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_24 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 375406816972029320293635615824413557498301653021106870644347271271972164344812507416531691616112053580651282028096675637373025155982636749494335992081211463209340941322752865874388036347228023440333731738992082593189077624753467869663657067987075 (-1105402274586912583869/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_25 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 744049948413645304342212582133289164820285490752730065901725812387485841151154025943325378504651082929750632315753880277383656507392971959711324091788332325991560662677897086565091747887549182429553259866978660638552310834094580213574086219043075 (-44886575893391127969/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_26 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 896160954125814162518686282424450817978408465140447124448795168888933999550830167526689610736512877962572572161636053190714251052996898468943394254526203828986346090677755528042274691903226964411522087696331904512855141235975599951236287516950787 (-278300552336701005561/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_27 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 1344770587263850065528747520328743601679507619543027395103025059667960357643631154188317580741993027424243266080747379134221913029240134304093893551290904158765080076232105388154086945983455086788494598967626731467113458766857415870233225219506436 (-7065489668992833573/1562500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_28 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 1422217048349405719574957136263713276094279651481208694751075020622407696451101416201836811364630548455587711180741837324691348100580796069837807044797796573194078880709517368184545147314928746195306328121944391981476260858398328652393024236482820 (-1121973484566681824937/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_29 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 837752898451905171066219946527003342516289297639346466493126833682113649294526916300321269428198095417555527241377345327282645936425839206522460302818561222903376799069533961010365850953960558489534605423861404377851145279793957597006429666062596 (-2253068319765953016069/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_30 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 2029282928058848681837669447990107113734527214428376406194012777403925563762339794424467389722984093144878957195990713625883042448195366765619812266518084225098437062705886018883278653348507471398201471337151465383959404658036460446772126834196740 (-1110046284339684618027/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_31 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 2258470554477931280934235045413449035654785756252937071233111916330606274917817548859759323824778239440576769231725840088292314695831088666518577962999484826850054144204686660623849908564661967706677580543802009000384932787121573250092174681272580 (-2256521433914453807331/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p28_5_32 : ReplayLeaf 143 8 := (decodeReplayLeaf 16 410546732094678173914556570429542660199190064966522362623764810966940943980952797758936838176594913390132523454393606464542566567420309051292800561444471025001540762019274624479333855810694305484334262193999376543900060782406744986863998114103556 (-224801688372270898461/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p28_5 : ChartTree 143 8 :=
  .split 0 false
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 1 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_0)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_1))
          (.split 1 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_2)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_3)))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_4)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_5)))
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_6)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_7))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_8))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_9)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_10))))
    (.split 2 false
      (.split 0 true
        (.split 1 false
          (.split 1 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_11)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_12))
          (.split 1 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_13)
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_14)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_15))))
        (.split 2 true
          (.split 1 false
            (.split 1 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_16)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_17))
            (.split 1 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_18)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_19)))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_20)))
      (.split 0 true
        (.split 1 true
          (.split 1 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_21)
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_22)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_23)))
          (.split 1 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_24)
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_25)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_26))))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_27)
            (.split 1 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_28)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_29)))
          (.split 1 true
            (.split 1 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_30)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_31))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p28_5_32)))))

private def supportIndex_Hlawka330_advB3Span2Cap64p28_5 {n : ℕ} (start : ℕ) (h : start+n≤143)
    (j : Fin n) : Fin 143 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_Hlawka330_advB3Span2Cap64p28_5_through64 : ∀ j : Fin 64, ((model_Hlawka330_advB3Span2Cap64p28_5.support (supportIndex_Hlawka330_advB3Span2Cap64p28_5 0 (by decide) j)).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB3Span2Cap64p28_5_through128 : ∀ j : Fin 64, ((model_Hlawka330_advB3Span2Cap64p28_5.support (supportIndex_Hlawka330_advB3Span2Cap64p28_5 64 (by decide) j)).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB3Span2Cap64p28_5_through143 : ∀ j : Fin 15, ((model_Hlawka330_advB3Span2Cap64p28_5.support (supportIndex_Hlawka330_advB3Span2Cap64p28_5 128 (by decide) j)).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB3Span2Cap64p28_5 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p28_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_Hlawka330_advB3Span2Cap64p28_5 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_Hlawka330_advB3Span2Cap64p28_5_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_Hlawka330_advB3Span2Cap64p28_5 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_Hlawka330_advB3Span2Cap64p28_5_through128 a
    rwa [hEq] at hValid
  by_cases ht143 : j.val<143
  · let a : Fin 15 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_Hlawka330_advB3Span2Cap64p28_5 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_Hlawka330_advB3Span2Cap64p28_5_through143 a
    rwa [hEq] at hValid
  omega

private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_0_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_0.Valid model_Hlawka330_advB3Span2Cap64p28_5 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p28_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_1_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_1.Valid model_Hlawka330_advB3Span2Cap64p28_5 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p28_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_2_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_2.Valid model_Hlawka330_advB3Span2Cap64p28_5 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p28_5_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_3_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_3.Valid model_Hlawka330_advB3Span2Cap64p28_5 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p28_5_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_4_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_4.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p28_5_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_5_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_5.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p28_5_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_6_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_6.Valid model_Hlawka330_advB3Span2Cap64p28_5 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p28_5_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_7_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_7.Valid model_Hlawka330_advB3Span2Cap64p28_5 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p28_5_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_8_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_8.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p28_5_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_9_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_9.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p28_5_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_10_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_10.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p28_5_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_11_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_11.Valid model_Hlawka330_advB3Span2Cap64p28_5 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p28_5_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_12_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_12.Valid model_Hlawka330_advB3Span2Cap64p28_5 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p28_5_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_13_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_13.Valid model_Hlawka330_advB3Span2Cap64p28_5 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p28_5_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_14_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_14.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p28_5_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_15_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_15.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p28_5_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_16_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_16.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p28_5_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_17_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_17.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p28_5_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_18_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_18.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p28_5_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_19_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_19.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p28_5_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_20_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_20.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p28_5_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_21_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_21.Valid model_Hlawka330_advB3Span2Cap64p28_5 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p28_5_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_22_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_22.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p28_5_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_23_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_23.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p28_5_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_24_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_24.Valid model_Hlawka330_advB3Span2Cap64p28_5 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p28_5_24 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_25_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_25.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p28_5_25 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_26_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_26.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p28_5_26 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_27_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_27.Valid model_Hlawka330_advB3Span2Cap64p28_5 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p28_5_27 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_28_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_28.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p28_5_28 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_29_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_29.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p28_5_29 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_30_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_30.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p28_5_30 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_31_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_31.Valid model_Hlawka330_advB3Span2Cap64p28_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p28_5_31 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p28_5_32_valid : leaf_Hlawka330_advB3Span2Cap64p28_5_32.Valid model_Hlawka330_advB3Span2Cap64p28_5 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p28_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p28_5_32 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p28_5 : tree_Hlawka330_advB3Span2Cap64p28_5.Valid model_Hlawka330_advB3Span2Cap64p28_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p28_5_0_valid,leaf_Hlawka330_advB3Span2Cap64p28_5_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p28_5_2_valid,leaf_Hlawka330_advB3Span2Cap64p28_5_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p28_5_4_valid,leaf_Hlawka330_advB3Span2Cap64p28_5_5_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p28_5_6_valid,leaf_Hlawka330_advB3Span2Cap64p28_5_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p28_5_8_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p28_5_9_valid,leaf_Hlawka330_advB3Span2Cap64p28_5_10_valid⟩⟩⟩,⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p28_5_11_valid,leaf_Hlawka330_advB3Span2Cap64p28_5_12_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p28_5_13_valid,⟨leaf_Hlawka330_advB3Span2Cap64p28_5_14_valid,leaf_Hlawka330_advB3Span2Cap64p28_5_15_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p28_5_16_valid,leaf_Hlawka330_advB3Span2Cap64p28_5_17_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p28_5_18_valid,leaf_Hlawka330_advB3Span2Cap64p28_5_19_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p28_5_20_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p28_5_21_valid,⟨leaf_Hlawka330_advB3Span2Cap64p28_5_22_valid,leaf_Hlawka330_advB3Span2Cap64p28_5_23_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p28_5_24_valid,⟨leaf_Hlawka330_advB3Span2Cap64p28_5_25_valid,leaf_Hlawka330_advB3Span2Cap64p28_5_26_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p28_5_27_valid,⟨leaf_Hlawka330_advB3Span2Cap64p28_5_28_valid,leaf_Hlawka330_advB3Span2Cap64p28_5_29_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p28_5_30_valid,leaf_Hlawka330_advB3Span2Cap64p28_5_31_valid⟩,leaf_Hlawka330_advB3Span2Cap64p28_5_32_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p28_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p28_5.orders model_Hlawka330_advB3Span2Cap64p28_5.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p28_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p28_5.orders model_Hlawka330_advB3Span2Cap64p28_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p28_5.orders model_Hlawka330_advB3Span2Cap64p28_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p28_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_1_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_1_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_1_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p28_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p28_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p28_5.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p28_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p28_5.signs i (model_Hlawka330_advB3Span2Cap64p28_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p28_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p28_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p28_5 valid_Hlawka330_advB3Span2Cap64p28_5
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
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![2,0,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![false,false,true]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,true]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p28_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p28_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p28_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p28_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p28_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p28_5 p ha hb X h

#print axioms solution
