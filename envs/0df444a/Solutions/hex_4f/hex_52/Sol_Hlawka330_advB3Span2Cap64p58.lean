-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p58
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:11:58.461252+00:00
-- url     : https://prove2.me/submissions/aa3ed307-c793-4959-b071-857b27b6ce7d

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
private def cap_Hlawka330_advB3Span2Cap64p58_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_0_0_valid : cap_Hlawka330_advB3Span2Cap64p58_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_0_1_valid : cap_Hlawka330_advB3Span2Cap64p58_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_0_2_valid : cap_Hlawka330_advB3Span2Cap64p58_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_0_3_valid : cap_Hlawka330_advB3Span2Cap64p58_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_0_4_valid : cap_Hlawka330_advB3Span2Cap64p58_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_0_5_valid : cap_Hlawka330_advB3Span2Cap64p58_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p58_0 : ChartReplay 64 15 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 10667465247011934478501717800014040373265536893892910982774355910676787655439290694848396293906900081699317938650734440449236868848057487231166984031312075824978517406225873979927649734504589570008465370895241351574321701480833902667151399064335416715100699906741101892203484895538748050486969187031373797184232944703126822781113712490268046681841927261991608269709988969131563516236937307 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p58_0_0,cap_Hlawka330_advB3Span2Cap64p58_0_1,cap_Hlawka330_advB3Span2Cap64p58_0_2,cap_Hlawka330_advB3Span2Cap64p58_0_3,cap_Hlawka330_advB3Span2Cap64p58_0_4,cap_Hlawka330_advB3Span2Cap64p58_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p58_0_0 : ReplayLeaf 15 6 := (decodeReplayLeaf 16 3947837172383754419567819926669981291963871228523020394239803543361006508545963016291759081408355873237692425663822244186614605029593878177639021077010846430258805285531007063397841645455152863935933245654000909006048017090443729494925272320803072 (-11307199356523341/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_0_1 : ReplayLeaf 15 6 := (decodeReplayLeaf 16 3618564811222449106585500928170801801201571682489581637701498499264921818025199030500319508427362204744270261647212061161973616125101356090665988643463580700488517907356534201676661659577478971527717596424188665677679764918795633226418218228064384 (-520968016289482132569/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_0_2 : ReplayLeaf 15 6 := (decodeReplayLeaf 16 3581447595398069190775980612824735883856448048424337521872139732352744952845833269997566216537730281709529404424530472308485378572585913276050543585128811925242839463089245675545616921316582013991694655626651325842098752246245640275001089475448962 (-20624968898805237/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_0_3 : ReplayLeaf 15 6 := (decodeReplayLeaf 16 3640447619681415866426238279913407106964304597669808538673595517171583944761780665424445250721514747480765113059312325768318676309605805887841795024174936025014286165913776252958548673752042950608341082060869456978752650007876952167878308488261760 (-131029627101299679/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_0_4 : ReplayLeaf 15 6 := (decodeReplayLeaf 16 3651499697322325352703481479354741674984239603559039113499966022459952649626584800732191774475165135492086729788401155579099287891827655327647242554546017818232331143036393787000641954876972059651145924541820924909108323217952964169769433972117636 (-525709690692117513/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p58_0 : ChartTree 15 6 :=
  .split 1 false
    (.split 2 false
      (.split 0 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p58_0_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p58_0_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p58_0_2))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p58_0_3))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p58_0_4)

private theorem support_Hlawka330_advB3Span2Cap64p58_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p58_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p58_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p58_0_0.Valid model_Hlawka330_advB3Span2Cap64p58_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p58_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p58_0_1.Valid model_Hlawka330_advB3Span2Cap64p58_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p58_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p58_0_2.Valid model_Hlawka330_advB3Span2Cap64p58_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p58_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p58_0_3.Valid model_Hlawka330_advB3Span2Cap64p58_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p58_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p58_0_4.Valid model_Hlawka330_advB3Span2Cap64p58_0 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p58_0_4 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p58_0 : tree_Hlawka330_advB3Span2Cap64p58_0.Valid model_Hlawka330_advB3Span2Cap64p58_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p58_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p58_0_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_0_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_0_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_0_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p58_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p58_0.orders model_Hlawka330_advB3Span2Cap64p58_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p58_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p58_0.orders model_Hlawka330_advB3Span2Cap64p58_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p58_0.orders model_Hlawka330_advB3Span2Cap64p58_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p58_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p58_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p58_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p58_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p58_0.signs i (model_Hlawka330_advB3Span2Cap64p58_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p58_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p58_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p58_0 valid_Hlawka330_advB3Span2Cap64p58_0
private def cap_Hlawka330_advB3Span2Cap64p58_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_1_1_valid : cap_Hlawka330_advB3Span2Cap64p58_1_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_1_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_1_2_valid : cap_Hlawka330_advB3Span2Cap64p58_1_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_1_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_1_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4895679095981/5000000000000:ℚ),(9313609/100000000:ℚ),(481123/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_1_3_valid : cap_Hlawka330_advB3Span2Cap64p58_1_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_1_3) (p:=(69/20:ℚ)) (caps:=![⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9791358212597/10000000000000:ℚ),(5111709/100000000:ℚ),(9313609/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_1_4_valid : cap_Hlawka330_advB3Span2Cap64p58_1_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_1_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_1_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9791358212597/10000000000000:ℚ),(9313609/100000000:ℚ),(5111709/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_1_5_valid : cap_Hlawka330_advB3Span2Cap64p58_1_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_1_5) (p:=(69/20:ℚ)) (caps:=![⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_1_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_1_9_valid : cap_Hlawka330_advB3Span2Cap64p58_1_9.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_1_9) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p58_1 : ChartReplay 64 44 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 35718424460472166202140629297530003017406850556152492095702914818288098845860678931992157704953645266008773172863767682719161625693205975818879985005834990020161451194533053195730884971564173790658969767541625685758387735094742250531912957611815003651454182270286532509409691761719546025254361092218619330010997530067576564131725453643480081701898905141743740470335997731956794436185994912357909004875277125454491944801664204837230093587234845699653717469053401353347841721296864621918224359864296321289154771511654138095297633501217893477935849919193413540642997533855466309161975538926225571361911011772811337537750626707582171268722813464190216092611330724905696127847888367529435063589063486524153064815208206691045244060850555160679811820517245311501172016169801495029505157938306867000190259418645229063636829703957182735601138073099063632513599668155875555266934775674228624861199535689642567035271802597483333323196863153554696461420038665009504132995859245478310587336435697490443945385359394693623933936875601704489053664121966299145842353912263440132778149750310984011918646100279076361604956590619492742120594127090245269207129 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p58_0_0,cap_Hlawka330_advB3Span2Cap64p58_1_1,cap_Hlawka330_advB3Span2Cap64p58_1_2,cap_Hlawka330_advB3Span2Cap64p58_1_3,cap_Hlawka330_advB3Span2Cap64p58_1_4,cap_Hlawka330_advB3Span2Cap64p58_1_5,cap_Hlawka330_advB3Span2Cap64p58_0_2,cap_Hlawka330_advB3Span2Cap64p58_0_3,cap_Hlawka330_advB3Span2Cap64p58_0_4,cap_Hlawka330_advB3Span2Cap64p58_1_9]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p58_1_0 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 3926809458635010902260788068755766093966930829491811782950641544193881563559172346525972025340337523282441969658312915071101360952981736424886785426220791962137914738052582030527946935870000607588682305414864438693735101242083450353881639488446594 (-2261385159102912447/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_1_1 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 3886846042525045352939349024580700206084821976854937311275592723885307349180841299799254873302818102056053296725916389612637940602691004309675649569854993329467707675275548395387260447416553193646258215506398537369433055130296787185488768192553090 (-2238370860677401923339/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_1_2 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 3801045549138483396596155672789496310421393176846485000820841292411637498267072209256484904647269118630002214055030803887393390665279477695522622228183680150176890472570698685815236169212105236810370594849153893573538931589316673542578531009482880 (-1094479883176992747/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_1_3 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 3897351629498704467757170850770746887976366247755149143773921263832890153944440148147136887205036059616614094109140050898289998775674260590553515430139057279098375033541088486784617613762582654015073243426178179840044755569629072918369573834801282 (-448884163659525172017/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_1_4 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 3655432497444224174564429225351964458909333689182510741900614002822117582619740066508089669349744809051303366942755185673631655125568618247496924227495212783673397549238542282553972254326472514786494115337556709277826090105212173971067811832823936 (-42102072450362931/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_1_5 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 3232317001659981450624953851176209249278819811959082312558543287765187743645588526385572682303884662164271514614046827101558852129378654745039986535379567989768333885071380255310583016684623212520172146998173736580652984741572499425720391261388930 (-1861438323728854653/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_1_6 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 3831566796342176856942341210613311078285704366752990059283578980680252921957710424647365158319426704812018497347660214962838884043238877190737253649717423548834278350448892646309057349351941946892263955450506090415349048139641391565497107671806082 (-55163411168172981/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_1_7 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 3886691323752657476668072771847425261454489607144754477360115967910114355293150789103678562517248596719340313638660616551195788342373453963030900743724686399400571236899462136406039855730662312402853955990797594062882908719296038740516764801466498 (-1119140889499316181/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_1_8 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 3755092458829526923634660299248948118862161127287512109676291451250559484359166282884107611942368701904101251903910948008984650188387307651325841774427151116048586328891064965878069596017545705440655857432859230101746906778488555735852765034401920 (-8649984483658383/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_1_9 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 3919850838588741063976220921834433718459972125660479143915674587664914581096590948747804142929885862543183979127182675083574075360842861594333014285363320247486434362233545067881626819349042322271587463578020772596005103069364307469163350479982722 (-35271527766251079/7812500000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p58_1 : ChartTree 44 10 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.split 2 true
                  (.split 2 false
                    (.leaf leaf_Hlawka330_advB3Span2Cap64p58_1_0)
                    (.leaf leaf_Hlawka330_advB3Span2Cap64p58_1_1))
                  (.leaf leaf_Hlawka330_advB3Span2Cap64p58_1_2))
                (.leaf leaf_Hlawka330_advB3Span2Cap64p58_1_3))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p58_1_4))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p58_1_5))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p58_1_6))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p58_1_7))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p58_1_8))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p58_1_9)

private theorem support_Hlawka330_advB3Span2Cap64p58_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p58_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p58_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p58_1_0.Valid model_Hlawka330_advB3Span2Cap64p58_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p58_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p58_1_1.Valid model_Hlawka330_advB3Span2Cap64p58_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p58_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p58_1_2.Valid model_Hlawka330_advB3Span2Cap64p58_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p58_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p58_1_3.Valid model_Hlawka330_advB3Span2Cap64p58_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p58_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p58_1_4.Valid model_Hlawka330_advB3Span2Cap64p58_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p58_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p58_1_5.Valid model_Hlawka330_advB3Span2Cap64p58_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p58_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p58_1_6.Valid model_Hlawka330_advB3Span2Cap64p58_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p58_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p58_1_7.Valid model_Hlawka330_advB3Span2Cap64p58_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p58_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_1_8_valid : leaf_Hlawka330_advB3Span2Cap64p58_1_8.Valid model_Hlawka330_advB3Span2Cap64p58_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p58_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_1_9_valid : leaf_Hlawka330_advB3Span2Cap64p58_1_9.Valid model_Hlawka330_advB3Span2Cap64p58_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p58_1_9 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p58_1 : tree_Hlawka330_advB3Span2Cap64p58_1.Valid model_Hlawka330_advB3Span2Cap64p58_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p58_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p58_1_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_1_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_1_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_1_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_1_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_1_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_1_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_1_8_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_1_9_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p58_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p58_1.orders model_Hlawka330_advB3Span2Cap64p58_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p58_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p58_1.orders model_Hlawka330_advB3Span2Cap64p58_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p58_1.orders model_Hlawka330_advB3Span2Cap64p58_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p58_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_1_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_1_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_1_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_1_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_1_9_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p58_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p58_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p58_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p58_1.signs i (model_Hlawka330_advB3Span2Cap64p58_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p58_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p58_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p58_1 valid_Hlawka330_advB3Span2Cap64p58_1
private def cap_Hlawka330_advB3Span2Cap64p58_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_2_1_valid : cap_Hlawka330_advB3Span2Cap64p58_2_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_2_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_2_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(967937/100000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_2_2_valid : cap_Hlawka330_advB3Span2Cap64p58_2_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_2_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_2_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(44381/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_2_3_valid : cap_Hlawka330_advB3Span2Cap64p58_2_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_2_3) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_2_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(967413/100000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_2_4_valid : cap_Hlawka330_advB3Span2Cap64p58_2_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_2_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_2_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4895679095981/5000000000000:ℚ),(481123/50000000:ℚ),(9313609/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_2_6_valid : cap_Hlawka330_advB3Span2Cap64p58_2_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_2_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_2_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_2_9_valid : cap_Hlawka330_advB3Span2Cap64p58_2_9.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_2_9) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_2_15 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_2_15_valid : cap_Hlawka330_advB3Span2Cap64p58_2_15.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_2_15) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p58_2_17 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p58_2_17_valid : cap_Hlawka330_advB3Span2Cap64p58_2_17.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p58_2_17) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p58_2 : ChartReplay 64 152 18 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 42918517436689128789346439950694773209424297456065178082981822409062770155164240452868980607332310047630131465318185768659829445068005042365068537229280750573071990501677422019310719800167792306111790049971831110135651639475972482670709966740420280160822824683060458820624908434198314542886723487569476099426486794128658873535248798352328140039732688474742046910689202528217982134584154229601494513425333173363190831296813081917352781715838337619804549211016601769574751815355017875701175608011460684712481244583560409005669034716313543012581461082727368172235817187780036525496266524554872016046432280950861852460719723134303561406545090129325336187988123323986192651746011575528185129086658678584735929171422042706001191868044975498620265528998618546147050474983008094773061509363626340829738699706736362917684519447303953637868766477873062823172330001962538601782964141378670837544046867975367451589494537508897367499813704096747907831721884569785683049215936227772140753300982598062312703239857846351915977087196363725187337630500654938260001173275564839232403091194042413708122355419976398775425260865537685370816964038155631168104795179174503833151377401542150793684501896874592594316274190024955860997295610015924886981903964003452322016281942183417666609698731463120088621846084415547192820538594354246503852308529571687887964513949703279174839791898676320197574248319124659169446542415350662165537543115275829885460225812833370671965433824488347252546224232241443189169861536197221276887385720232267155315958180970433905901256504836072096740365359789274492432457316997323433649043871687229727179031882379794925011320313410510886199762607934069734479399040679088408813581491865551048245943791174900757036361929460003230883007880505402174887542198035183765019109970618822514899323097390846988668659495008529466892113687116195679613613950378180566064352727569964632420523151871663542330035672097503108789917976480739294963462655986876029061245835367713271493118929449916903849592218331054870961363694440223862247384007020431965863144386575755462048966639705939543915374792671685902042209941688804434722120536771274100493208270607974409887585322897772253321374526792358828228637414241224012433300020803361909299181402992107702478586528957008107762475849374133182032121319218664659519213404165736146049653089612570264523082515646373930012096899352956776165090165905471630082939641190593925438632533858460636664356452914948717319779945278530430913923108766500042363364536095602121589163343443277478157699921268735248999692030361596364314959892597634503783213292249748195125050888896421189928434659988255545944393765085292147102494973281459492669513312313282412156170777318834075675552008993415416212265740828339206069560790992591522857734595027509966749432213523715010262672257633910773169696650512784727864099788750690496183645418647891807205883119485171536389611525947986110191554873401509868997018260289316357322303852221947205959542575049533201145498664358849502803126649590108606717315547736373415816710047816262319561038360967175085511638615819381790214240122959195946171207514206360546478431762204723856883787367422013419331080031907503107057078844619364667997685608334087623579798284207448856404931590293675826884002362426455703104979449866310862503115707177532769731818466513275837671806630321607790125302453853693172587842763508861593897639368005730756671999852960565150341199058259701711332524864495187563283934017983963103311646685520751126874099178719637690561449139228117518654358171223252861636047324135887589606679364811140098975754937271586876073628511013440643072491801209669104135768720356257600990032605647213531664892893450812919803272969224277200258265496377136666435610024440911162041591352932829912012718477843461165905784177564157106008335764298636999973247648057114805600237776063669933282578821511198216660809459517007729687332833973778790896661815455179840825132208859090317495156058331743251229845373968 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p58_0_0,cap_Hlawka330_advB3Span2Cap64p58_2_1,cap_Hlawka330_advB3Span2Cap64p58_2_2,cap_Hlawka330_advB3Span2Cap64p58_2_3,cap_Hlawka330_advB3Span2Cap64p58_2_4,cap_Hlawka330_advB3Span2Cap64p58_1_2,cap_Hlawka330_advB3Span2Cap64p58_2_6,cap_Hlawka330_advB3Span2Cap64p58_1_3,cap_Hlawka330_advB3Span2Cap64p58_1_1,cap_Hlawka330_advB3Span2Cap64p58_2_9,cap_Hlawka330_advB3Span2Cap64p58_1_5,cap_Hlawka330_advB3Span2Cap64p58_1_4,cap_Hlawka330_advB3Span2Cap64p58_0_2,cap_Hlawka330_advB3Span2Cap64p58_0_3,cap_Hlawka330_advB3Span2Cap64p58_0_4,cap_Hlawka330_advB3Span2Cap64p58_2_15,cap_Hlawka330_advB3Span2Cap64p58_0_1,cap_Hlawka330_advB3Span2Cap64p58_2_17]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p58_2_0 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3930023441591658594271432004442834324379130346253222343270082543971666662760697256975221628903840414011019064923260113236928944170003370066686380333466531084548735981704071507891508333087797532341912569212200195114710971522810608405163891127742592 (-2263235974431407769/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_1 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3928825543217564103513249725419338958199069752425941333610923105405491667128189585566891573568527792778799327625520751271911716949394790486818953051128631567638458817527375478676017527916086192774584982920985217679759661058644220168230421810593920 (-1131273072758417571/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_2 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3927153564645450999220976443837877695126792721214730315294742929533554500739381837347687954157732023784594447954876795570441959201204202580199864513381519841299669656732846236776044938804810612466054484522126940098154030702189553980392316833030272 (-1130791635129228243/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_3 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3926676020205559169834884912585285695765472180304305091983973535313845386159952793261632456422079545370199745835829585432862253111441693693275039781093633404311976638670566526530655464265073417665334890113110792767966465280675591810444097289375874 (-452261665738754568693/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_4 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3879143287696225686350164365202469932788652496183210243478353841454883946239309665893809401540222017822173310722916695220053101227064659015340799374192515981902556745498332980811924436902455372960291642260520810712940994274814821857561181469728898 (-1116967490410669031649/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_5 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3921744346312228618256719718930627789224265800414284709978359606432345934170443064832209225269425128432013930709021012557952321410700825591678416993599439924729123950661568124176763589147456525411286206521254832477396960814531617686944867817005186 (-1129234127464084443/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_6 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3912330047622531289367276832746046824501817334950349470486054259842218589775087912910620618499993191524068960772615099805396182171106763519441100864577420165083523349657264707905157126995932639346262814212491143633344516367872887972964779627503746 (-2253046684740574503/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_7 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3915158431807053580919906032372114801500076322801404617520395284857813910400045235768772418905849985663911576410691063204463670264429300753939221685799485213399818838668773651697641536294064768029200511195855485630530350063163314673741818577686656 (-2254675483130894559/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_8 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3649301414454780604993805646318535292252797731367984498578277323097188927287913115553315203469388298638931016107959995082177847858949205440976408963786458398115349032261453777715393570204861993858443135680563215366924898127671243075689019209924736 (-1050786403036124253/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_9 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3251372754327926489074733775271999921295559418408404180849673235472797405493262468262103281770434089519874793584820608405690786122951309966718969494592892611377032468033822378258175820711580706814122949756647246188697899424527023693439616586289282 (-936206099622057417/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_10 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3810011840608470968982166082135676799263700841542689086514450808348374407283929671772811842242026385100389977259602877888184142970426544288458454955761143578539113091361061906881076913672088667942011020999548793047499346565939677131803306703155330 (-274265408478119859/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_11 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3870518810106717266682321190166217284698664605654800595914034552964349118572625161958493099972985067768749302911272289743323304464767455635016636911165970840967901167862589647668040943455932958601129371806979880632597802856880658875728665443741966 (-1114484131646276743809/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_12 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3913083507206515873457412611161567996698279036276614521874232604469139728986434836929326755166068295286320853931103767861618065723295505147039713431715314543416973640007303581025530427760834363881104643191044413794188650070283998071062013857054850 (-281685067280023821/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_13 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3825651720554653696472909141143953805434323393020620821997312318359676835665310731332299628860736824182110824720482329456787381485964617410352335003437878838760422299308266989732989567348344904746809077768810704823141756683547974240991774732640386 (-2203130071610696697/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_14 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3806423771623366154035718331966084520711008938055220888021169932407917601068829085449631839618872453695309436935650132139783527914128425404692874025884836045771566987462883933317509280355597370166467847099932856618402680072088241539953442984210562 (-2192056981500443493/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_15 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3877010096110194211992052802756466262808254690256784831104113789222900752534966065729052062565291300738089381950805469715243956897023664364178998948680093237703043003721589674313914616970920262367972779570914693646535427291695220085426233609392258 (-279088309072009701/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_16 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3790104717941490828879024358801673267811948110625572439019425334985472311576240529375357936620235542934835310388039528753725730195500541104428487756560950009421965994956338521143445612464475010755179997342058864504206212201605935968303668553351298 (-21826590950463159/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_17 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3748944809991725908457421185306329157469816434724241868914537208039240183418455777329927022933822043393086001519515794621230336403425557372232468992531582819468470719716948641145557667325145783241634437280325926111237842648293239963666808187568398 (-137127549918585237729/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_18 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3583886708193139759142397101034418332600821191547313937344855163484949180317719147565754603075581037604828328751740445713874596067241701232263560726576097884348945013583154511635229591054554243441674748519445910512349316243240553026929189488922752 (-2190422695363041987/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_19 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3178891776052629477874228991978979301923811948647601328955074145069913835059206578880513793668890126352410154049982032341587707804700239256641957855104916900212338977976905390665506893041186726694873737479744300202409078398124310219536001121542274 (-2213554843025690739/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_20 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3215302208394056530804153398524961030484834608538967181223061113738378228990152683689875232862936186373055092288747944855061122380559608847612999344426600654011184395917653799370161644851694443745955940682139574817473379342192130597183232076243214 (-34814578508641858347/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_21 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 3244386081736562557068289199785501988499542750782456735084698672306436510721422751392552544931039651202836334402040978546241367118472405565273257433469086306974664929255924788968443923044840201663079884049798271254911399728861481080081677206405250 (-452604668441492118207/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_22 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 2866483995503990627017078715155456982655183770092337427090656724029748331916646224709615095337372221494213531615638799948345689989640601122771957203392762285102329413134181685274173391244283630504196292439069792300560931408018332396273733368225922 (-2245361549647765689501/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_23 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 2817340104007312930031260379658729857269983670612100755804310417242675170607660842639513054807733941835505695238440110223166377206340322671823692797809352074140737625206418107552244445949497221450824492213595494733415892993533283438245637419397250 (-21133878218462051139/5000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_24 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 2597467537469375092189594891645301917523666026558430559209541598401802100269571147967438402604193900573193678954402788022965995606124048784672415940553630328726809084132307182897301659489418400202120482049029574532539698602063755895768503639048448 (-2237343259052834031/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_25 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 2193445666591300999968483368209878922515357804149434015985788945784466139483669317501815637089138576359071793243272003264298749673042467691076098434616907350507114884693377897461566025203022888221342634020692028722262897826383721232605215777505410 (-2236289262282352059687/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_2_26 : ReplayLeaf 152 18 := (decodeReplayLeaf 16 2513610353539096020997235961062358384451711700162507854241594212689593599038863496107545635072462352954204337231721868502608691533556042206864898854141057817454278296726287386240210094700044225670668064345996129959005142786403108619637839979475074 (-556706942949284976621/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p58_2 : ChartTree 152 18 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 false
                  (.split 1 false
                    (.split 2 true
                      (.split 1 true
                        (.split 2 true
                          (.split 1 false
                            (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_0)
                            (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_1))
                          (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_2))
                        (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_3))
                      (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_4))
                    (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_5))
                  (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_6))
                (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_7))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_8))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_9))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_10))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_11))
      (.split 2 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_12)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_13)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_14))))
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_15)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_16))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_17)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_18)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_19)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_20))
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_21)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_22))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_23))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_24)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_25))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p58_2_26)))))

private def supportIndex_Hlawka330_advB3Span2Cap64p58_2 {n : ℕ} (start : ℕ) (h : start+n≤152)
    (j : Fin n) : Fin 152 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_Hlawka330_advB3Span2Cap64p58_2_through64 : ∀ j : Fin 64, ((model_Hlawka330_advB3Span2Cap64p58_2.support (supportIndex_Hlawka330_advB3Span2Cap64p58_2 0 (by decide) j)).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB3Span2Cap64p58_2_through128 : ∀ j : Fin 64, ((model_Hlawka330_advB3Span2Cap64p58_2.support (supportIndex_Hlawka330_advB3Span2Cap64p58_2 64 (by decide) j)).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB3Span2Cap64p58_2_through152 : ∀ j : Fin 24, ((model_Hlawka330_advB3Span2Cap64p58_2.support (supportIndex_Hlawka330_advB3Span2Cap64p58_2 128 (by decide) j)).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB3Span2Cap64p58_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p58_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_Hlawka330_advB3Span2Cap64p58_2 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_Hlawka330_advB3Span2Cap64p58_2_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_Hlawka330_advB3Span2Cap64p58_2 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_Hlawka330_advB3Span2Cap64p58_2_through128 a
    rwa [hEq] at hValid
  by_cases ht152 : j.val<152
  · let a : Fin 24 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_Hlawka330_advB3Span2Cap64p58_2 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_Hlawka330_advB3Span2Cap64p58_2_through152 a
    rwa [hEq] at hValid
  omega

private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_0.Valid model_Hlawka330_advB3Span2Cap64p58_2 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p58_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_1.Valid model_Hlawka330_advB3Span2Cap64p58_2 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p58_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_2.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p58_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_3.Valid model_Hlawka330_advB3Span2Cap64p58_2 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p58_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_4.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p58_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_5_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_5.Valid model_Hlawka330_advB3Span2Cap64p58_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p58_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_6_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_6.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p58_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_7_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_7.Valid model_Hlawka330_advB3Span2Cap64p58_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p58_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_8_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_8.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p58_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_9_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_9.Valid model_Hlawka330_advB3Span2Cap64p58_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p58_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_10_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_10.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p58_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_11_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_11.Valid model_Hlawka330_advB3Span2Cap64p58_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p58_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_12_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_12.Valid model_Hlawka330_advB3Span2Cap64p58_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p58_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_13_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_13.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p58_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_14_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_14.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p58_2_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_15_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_15.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p58_2_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_16_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_16.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p58_2_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_17_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_17.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p58_2_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_18_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_18.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p58_2_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_19_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_19.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p58_2_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_20_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_20.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p58_2_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_21_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_21.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p58_2_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_22_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_22.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p58_2_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_23_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_23.Valid model_Hlawka330_advB3Span2Cap64p58_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p58_2_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_24_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_24.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p58_2_24 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_25_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_25.Valid model_Hlawka330_advB3Span2Cap64p58_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p58_2_25 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_2_26_valid : leaf_Hlawka330_advB3Span2Cap64p58_2_26.Valid model_Hlawka330_advB3Span2Cap64p58_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p58_2_26 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p58_2 : tree_Hlawka330_advB3Span2Cap64p58_2.Valid model_Hlawka330_advB3Span2Cap64p58_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p58_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p58_2_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_2_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_2_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_2_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_2_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_2_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_2_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_2_8_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_2_9_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_2_10_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_2_11_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p58_2_12_valid,⟨leaf_Hlawka330_advB3Span2Cap64p58_2_13_valid,leaf_Hlawka330_advB3Span2Cap64p58_2_14_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p58_2_15_valid,leaf_Hlawka330_advB3Span2Cap64p58_2_16_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p58_2_17_valid,leaf_Hlawka330_advB3Span2Cap64p58_2_18_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p58_2_19_valid,leaf_Hlawka330_advB3Span2Cap64p58_2_20_valid⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p58_2_21_valid,leaf_Hlawka330_advB3Span2Cap64p58_2_22_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_2_23_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p58_2_24_valid,leaf_Hlawka330_advB3Span2Cap64p58_2_25_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_2_26_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p58_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p58_2.orders model_Hlawka330_advB3Span2Cap64p58_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p58_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p58_2.orders model_Hlawka330_advB3Span2Cap64p58_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p58_2.orders model_Hlawka330_advB3Span2Cap64p58_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p58_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_2_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_2_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_2_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_2_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_2_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_1_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_1_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_2_9_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_1_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_1_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_2_15_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_2_17_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p58_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p58_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p58_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p58_2.signs i (model_Hlawka330_advB3Span2Cap64p58_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p58_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p58_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p58_2 valid_Hlawka330_advB3Span2Cap64p58_2
private def model_Hlawka330_advB3Span2Cap64p58_3 : ChartReplay 64 21 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1109436194397656821601736369976725908560427083878893707292187951037181504346512904488283137801178354170698475459585557106411827884320430395076339555116373992556250689189078182631283975540525136032512499892181907853396971452932535904000306707279608478890368498174380269420829976837255872895851030329541885874855956146594236085953323080250092959113932949386629219482376334285782577248033484175711736878728949247138220785098498663373877029627206726502104089227691790973809867813786893156490398574465443672276722510415442131438770442313926625379052 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p58_0_0,cap_Hlawka330_advB3Span2Cap64p58_0_4,cap_Hlawka330_advB3Span2Cap64p58_0_2,cap_Hlawka330_advB3Span2Cap64p58_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p58_3_0 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3930021123414766311847189922829721759450433908439355480742715054137995826632111480437735362443696502511341881604940532909598341291107048133144507836023098438921859695630627225203164982999078824917242070482389232341194867708431587567528420871995904 (-2263234692369743271/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_3_1 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3519602100143216744161233005688485054363616242871981636240902471398435903562481585805051234263710826572338034626493964104819389046970363297210186815335063147010814903753984208591368235432027624394243336208955479080540341133751556534316668384714880 (-2026881098936466597/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_3_2 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3301162479488131772217489098355564777213628980746041207225093885842642598011152224484388078107225733411619866924154194066952542326835969188442167522342192507320814031243041498108509860508070141137199488045288402640807358070296511087612295360991362 (-47527132253296707/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_3_3 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3791182279492616768154144958399576607321179679309122751668652945370221586008740262146782286030529522317177677033275531758919060230496691449237406668510507733099874561346078821681838216114844813464223653632099294605360930964324878790400921208287360 (-2183279671726722999/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_3_4 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3762255391005528430640576018094943362003210032533400536086232446280158159147379203334770876769861719987134330397332134208900536935414336360079785773986230487156150586119550152695117658272852161207247477530441875578051941250173609703871652965261440 (-270827646698145531/62500000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p58_3 : ChartTree 21 4 :=
  .split 1 true
    (.split 1 false
      (.split 2 true
        (.split 2 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p58_3_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p58_3_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p58_3_2))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p58_3_3))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p58_3_4)

private theorem support_Hlawka330_advB3Span2Cap64p58_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p58_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p58_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p58_3_0.Valid model_Hlawka330_advB3Span2Cap64p58_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p58_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_3_1_valid : leaf_Hlawka330_advB3Span2Cap64p58_3_1.Valid model_Hlawka330_advB3Span2Cap64p58_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p58_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_3_2_valid : leaf_Hlawka330_advB3Span2Cap64p58_3_2.Valid model_Hlawka330_advB3Span2Cap64p58_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p58_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_3_3_valid : leaf_Hlawka330_advB3Span2Cap64p58_3_3.Valid model_Hlawka330_advB3Span2Cap64p58_3 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p58_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_3_4_valid : leaf_Hlawka330_advB3Span2Cap64p58_3_4.Valid model_Hlawka330_advB3Span2Cap64p58_3 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p58_3_4 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p58_3 : tree_Hlawka330_advB3Span2Cap64p58_3.Valid model_Hlawka330_advB3Span2Cap64p58_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p58_3_0_valid,leaf_Hlawka330_advB3Span2Cap64p58_3_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_3_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_3_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_3_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p58_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p58_3.orders model_Hlawka330_advB3Span2Cap64p58_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p58_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p58_3.orders model_Hlawka330_advB3Span2Cap64p58_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p58_3.orders model_Hlawka330_advB3Span2Cap64p58_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p58_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_3_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p58_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p58_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p58_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p58_3.signs i (model_Hlawka330_advB3Span2Cap64p58_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p58_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p58_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p58_3 valid_Hlawka330_advB3Span2Cap64p58_3
private def model_Hlawka330_advB3Span2Cap64p58_4 : ChartReplay 64 32 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1451811745626906679063678986560233081464770615120657107471620947899533779144688705965430018683164887435387145297453147182799506673831355876885852327079494401384359162548190645338833434596153661056744930747566455049217180724034802348595180000763712442997986604484562206092459301237710470199676804652743648219870924876055956237496803252940347820499745379700756701339403643324718484873324360229401349812596777626020619619074454357477644904197571473988707961450355849327447891613346124532332335177443653906393574349248913867672061351122340553610757253539953078719134010694908901056184642513132614987868645063445576965961726966068030644573094400011877101597687346135306936088729771021654469981166899200149857794399807541961914702405522043401941200065800334264335128871047616497789841363058827013012592389757788366523669526704027372432 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p58_0_0,cap_Hlawka330_advB3Span2Cap64p58_2_9,cap_Hlawka330_advB3Span2Cap64p58_1_4,cap_Hlawka330_advB3Span2Cap64p58_2_15,cap_Hlawka330_advB3Span2Cap64p58_0_5,cap_Hlawka330_advB3Span2Cap64p58_0_4,cap_Hlawka330_advB3Span2Cap64p58_0_2,cap_Hlawka330_advB3Span2Cap64p58_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p58_4_0 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 3928871802567692379314827040729432844626539010214617301383429599702846122024085630918804062411671835491952277552629378202154029203148304469528887950983423906503113463305868043765425660913189186785502712953165097625278732443438365644712999300071680 (-2262572775125138541/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_4_1 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 3859609313368172608435883367597450367953389664864531812451473010261659313601773878442220167812224068518177491313919639912690181710137717019845942338888735349114044993250384422996355945114907303535944059687184505679653442665132597931280234638704896 (-2222685665391134703/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_4_2 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 3213026097295552446683747088219801601177994811895481984144642558717574754440739027545482197544090878122165977025501755188664222339649349015921658918066452223619678437741236011752641585699081106542112153039049652984361605143208643817663190944084098 (-925164526711282293/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_4_3 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 3539443011510632619560305233348598967969860376967422678599726467649205903830095780789892530788807927366465286735229074031813088551346600096182823072623372170927702498845632666678843401400140570435215241093987310586716540089039138321420375365894274 (-509576803603185729/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_4_4 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 3621004627284667610242936032999482804723678601189516947470728776045999256295182222214100308247865954272864936087525395360052686823329656582746935259634681543392996733476155358719700084408173693591967317148699135751172679028849714171604785359343746 (-1042638575041254543/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_4_5 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 3717116006832834348377233238977733870547415405915887196438337243753476833830752936901558322239266407176683518254527544623319080627110051494464834176846737384473831759721831875693105994048002807446707107439211817511428125573795811467806659660714112 (-1070313053899384509/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_4_6 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 3877002282030781213965026174658686582908284483111942945534339251469582243277561624388873247495459166895353292203131272859058807233452020645484243069775648152745442911978005190088214166335763081057899898991765167364203352960640444024677577107898500 (-2232701976745804989/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_4_7 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 3899439265001754673743745121144997521571977233188697526122104682979287410244438759432788966730942264397408859960760405960363075754006841994250850726174192897668583615024867941446341951353546209701621398216644657011544831226812939824737835808817290 (-561405777448328169/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p58_4 : ChartTree 32 8 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 0 true
          (.split 1 false
            (.split 1 true
              (.split 2 true
                (.leaf leaf_Hlawka330_advB3Span2Cap64p58_4_0)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p58_4_1))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p58_4_2))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p58_4_3))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p58_4_4))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p58_4_5))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p58_4_6))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p58_4_7)

private theorem support_Hlawka330_advB3Span2Cap64p58_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p58_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p58_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p58_4_0.Valid model_Hlawka330_advB3Span2Cap64p58_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p58_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_4_1_valid : leaf_Hlawka330_advB3Span2Cap64p58_4_1.Valid model_Hlawka330_advB3Span2Cap64p58_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p58_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_4_2_valid : leaf_Hlawka330_advB3Span2Cap64p58_4_2.Valid model_Hlawka330_advB3Span2Cap64p58_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p58_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_4_3_valid : leaf_Hlawka330_advB3Span2Cap64p58_4_3.Valid model_Hlawka330_advB3Span2Cap64p58_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p58_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_4_4_valid : leaf_Hlawka330_advB3Span2Cap64p58_4_4.Valid model_Hlawka330_advB3Span2Cap64p58_4 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p58_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_4_5_valid : leaf_Hlawka330_advB3Span2Cap64p58_4_5.Valid model_Hlawka330_advB3Span2Cap64p58_4 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p58_4_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_4_6_valid : leaf_Hlawka330_advB3Span2Cap64p58_4_6.Valid model_Hlawka330_advB3Span2Cap64p58_4 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_4) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p58_4_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_4_7_valid : leaf_Hlawka330_advB3Span2Cap64p58_4_7.Valid model_Hlawka330_advB3Span2Cap64p58_4 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_4) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p58_4_7 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p58_4 : tree_Hlawka330_advB3Span2Cap64p58_4.Valid model_Hlawka330_advB3Span2Cap64p58_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p58_4_0_valid,leaf_Hlawka330_advB3Span2Cap64p58_4_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_4_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_4_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_4_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_4_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_4_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p58_4_7_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p58_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p58_4.orders model_Hlawka330_advB3Span2Cap64p58_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p58_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p58_4.orders model_Hlawka330_advB3Span2Cap64p58_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p58_4.orders model_Hlawka330_advB3Span2Cap64p58_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p58_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_2_9_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_1_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_2_15_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_3_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p58_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p58_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p58_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p58_4.signs i (model_Hlawka330_advB3Span2Cap64p58_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p58_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p58_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p58_4 valid_Hlawka330_advB3Span2Cap64p58_4

private def model_Hlawka330_advB3Span2Cap64p58_5 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 143259297791516063898192481659283863946567343672048271699338986448100710527018181494021339298849057897516362542012322140002912957127416569748835826954325928 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p58_5_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3926213530892002814207670469206878140866869877279137444955498649010539993232302707379811942283809307395044870152147899971195620457352280407619475315326280608135146432213515910119088101432211900558462094616853217127049517744245849938465516831485986 (-17664390173545803/3906250000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p58_5 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p58_5_0

private theorem support_Hlawka330_advB3Span2Cap64p58_5 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p58_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p58_5_0_valid : leaf_Hlawka330_advB3Span2Cap64p58_5_0.Valid model_Hlawka330_advB3Span2Cap64p58_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p58_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p58_5 : tree_Hlawka330_advB3Span2Cap64p58_5.Valid model_Hlawka330_advB3Span2Cap64p58_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p58_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p58_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p58_5.orders model_Hlawka330_advB3Span2Cap64p58_5.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p58_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p58_5.orders model_Hlawka330_advB3Span2Cap64p58_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p58_5.orders model_Hlawka330_advB3Span2Cap64p58_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p58_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p58_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p58_5.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p58_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p58_5.signs i (model_Hlawka330_advB3Span2Cap64p58_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p58_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p58_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p58_5 valid_Hlawka330_advB3Span2Cap64p58_5
private def model_Hlawka330_advB3Span2Cap64p58_6 : ChartReplay 64 12 3 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 8777261942224832167667348835072369101380426837745772637013972570413526464253550434096872299824051384916808351842910691762538024038855016900785548459477849178070321995716571848620481435548596192086355945609316496306257546384830620252338915855192817531111206288823952551108436046507583934108478486556330799151194 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p58_0_1,cap_Hlawka330_advB3Span2Cap64p58_0_4,cap_Hlawka330_advB3Span2Cap64p58_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p58_6_0 : ReplayLeaf 12 3 := (decodeReplayLeaf 16 3920997033804049952385321743338034133064088234878077264682601541199725427920965216811987974811082739538337120841530523923530180496521822828255087005581697030396546594801876662763551297273613706290773455798883485367056120948465723996710329530679552 (-1129018927803036789/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p58_6_1 : ReplayLeaf 12 3 := (decodeReplayLeaf 16 3614745549674429436320906660065728792914880158877957968154421480850965338367711537069913333502394179433317485022312176846721530436266613521900452910936326757521649538684246717171210808491936702654021316434181102951271978561842666717911304653971584 (-1040836335190667817/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p58_6 : ChartTree 12 3 :=
  .split 0 false
    (.leaf leaf_Hlawka330_advB3Span2Cap64p58_6_0)
    (.leaf leaf_Hlawka330_advB3Span2Cap64p58_6_1)

private theorem support_Hlawka330_advB3Span2Cap64p58_6 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p58_6.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p58_6_0_valid : leaf_Hlawka330_advB3Span2Cap64p58_6_0.Valid model_Hlawka330_advB3Span2Cap64p58_6 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_6) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p58_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p58_6_1_valid : leaf_Hlawka330_advB3Span2Cap64p58_6_1.Valid model_Hlawka330_advB3Span2Cap64p58_6 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p58_6) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p58_6_1 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p58_6 : tree_Hlawka330_advB3Span2Cap64p58_6.Valid model_Hlawka330_advB3Span2Cap64p58_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB3Span2Cap64p58_6_0_valid,leaf_Hlawka330_advB3Span2Cap64p58_6_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p58_6 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p58_6.orders model_Hlawka330_advB3Span2Cap64p58_6.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p58_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p58_6.orders model_Hlawka330_advB3Span2Cap64p58_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p58_6.orders model_Hlawka330_advB3Span2Cap64p58_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p58_6.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p58_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p58_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p58_6.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p58_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p58_6.signs i (model_Hlawka330_advB3Span2Cap64p58_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p58_6 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p58_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p58_6 valid_Hlawka330_advB3Span2Cap64p58_6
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
    let O : Fin 7 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 7 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p58_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p58_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p58_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p58_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p58_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p58_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p58_6 p ha hb X h

#print axioms solution
