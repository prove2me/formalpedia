-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p36
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:06:10.310719+00:00
-- url     : https://prove2.me/submissions/1fbd7553-50d8-4b76-8509-33fd87fef4db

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
private def cap_Hlawka330_advB3Span2Cap64p36_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p36_0_0_valid : cap_Hlawka330_advB3Span2Cap64p36_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p36_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p36_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p36_0_1_valid : cap_Hlawka330_advB3Span2Cap64p36_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p36_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p36_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p36_0_2_valid : cap_Hlawka330_advB3Span2Cap64p36_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p36_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p36_0 : ChartReplay 64 9 3 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 36893825001358430401575949305481773430184528624955717927204365155941236695538505513466072656974278527133421956461215129884043122171152038133868510792879950096176398710883167455244409295006903639714677738718125887619654641463263147909 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p36_0_0,cap_Hlawka330_advB3Span2Cap64p36_0_1,cap_Hlawka330_advB3Span2Cap64p36_0_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p36_0_0 : ReplayLeaf 9 3 := (decodeReplayLeaf 15 848601633864299800319013676620832409636434801547721564162356752929266359994346233702129480889186347687652039933417695263581246591423382895234384673612273523497300291529969745216495687380881830043775895030955805033352637792681205890 (-220089000607787223/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_0_1 : ReplayLeaf 9 3 := (decodeReplayLeaf 16 3400052441488025366074330250431879086334419493158048587632387160324232685183919124758003619468793387806365130225593416884578486889392328851315673325948762059598904621917121310077711694279328313512009411525267416145575145236333837730418210730008706 (-1105636255281400226031/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_0_2 : ReplayLeaf 9 3 := (decodeReplayLeaf 16 3467088881791149153411745596113463551410262325443901392830500454237096354082161240433783315449130136408030139831858445317220721772570276296804140432534116695073021620740601370297826609780017185777486959379058676063260896985943013848846131992256642 (-499159904269993863/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p36_0 : ChartTree 9 3 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p36_0_0)
      (.leaf leaf_Hlawka330_advB3Span2Cap64p36_0_1))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p36_0_2)

private theorem support_Hlawka330_advB3Span2Cap64p36_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p36_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p36_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p36_0_0.Valid model_Hlawka330_advB3Span2Cap64p36_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p36_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p36_0_1.Valid model_Hlawka330_advB3Span2Cap64p36_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p36_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p36_0_2.Valid model_Hlawka330_advB3Span2Cap64p36_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p36_0_2 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p36_0 : tree_Hlawka330_advB3Span2Cap64p36_0.Valid model_Hlawka330_advB3Span2Cap64p36_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p36_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p36_0_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p36_0_2_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p36_0.orders model_Hlawka330_advB3Span2Cap64p36_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p36_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p36_0.orders model_Hlawka330_advB3Span2Cap64p36_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p36_0.orders model_Hlawka330_advB3Span2Cap64p36_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p36_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p36_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_0_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p36_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p36_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p36_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p36_0.signs i (model_Hlawka330_advB3Span2Cap64p36_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p36_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p36_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p36_0 valid_Hlawka330_advB3Span2Cap64p36_0
private def cap_Hlawka330_advB3Span2Cap64p36_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p36_1_0_valid : cap_Hlawka330_advB3Span2Cap64p36_1_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p36_1_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p36_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p36_1_1_valid : cap_Hlawka330_advB3Span2Cap64p36_1_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p36_1_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p36_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p36_1_2_valid : cap_Hlawka330_advB3Span2Cap64p36_1_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p36_1_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p36_1_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p36_1_4_valid : cap_Hlawka330_advB3Span2Cap64p36_1_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p36_1_4) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p36_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p36_1_5_valid : cap_Hlawka330_advB3Span2Cap64p36_1_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p36_1_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p36_1 : ChartReplay 64 37 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 3779355932526850726723079965201810819662676491159404612418696359504335419171217882350872436036509990080565923942456518802761434340694214663259149848520998045990231266401654032978505561333703231608995937186740429430270517310482364990537949503931285006869502339783510220028505056497128308791935479045187994455844999269796555908173992835057386903401534921194123383711732249860383054460889141614294427503080088009571715084440410331897052577348100203108140157243299975067640464040011113845855223077536667408695712520591178074457577228480793399803458380134640546749796356196895147294222545289857198238550776725763735709229320669764241298118561265345837526380973625635635467475301071259180900650248510004920492528466458808736705743802060082329465320485943096779145589099307991828807367508507788582209654918942917627460774047013351551879148564930405123281610936460158139436626282059230398824916918571126672837954158181983003497719558487140408548282967812986964017342 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p36_1_0,cap_Hlawka330_advB3Span2Cap64p36_1_1,cap_Hlawka330_advB3Span2Cap64p36_1_2,cap_Hlawka330_advB3Span2Cap64p36_0_0,cap_Hlawka330_advB3Span2Cap64p36_1_4,cap_Hlawka330_advB3Span2Cap64p36_1_5,cap_Hlawka330_advB3Span2Cap64p36_0_1]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p36_1_0 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3385531459573066765896666405329052769868356966884663675080678417667904388248441595519690410323911721629003447499931571103650357908667698116658609656407975169648882349152392353827370918613703998404521059036123850019399136296690868627654065638154373 (-564265665825410411439/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_1_1 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2820602690537912689595885707324365406474341010667431815210632950191255859454486761372410189066101122796331117859759169842817179269536726021519100649947584199297308597612384729532560140402102704496808058820933092172605156554617552116306219637473413 (-110268563082761626311/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_1_2 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2651964307786704833512197558671378788834901845241561273482088904624799407767430970266392893009229491512882940666967523730054825486989610734691631661907873349355522281266012902252933635014717520482092148197219536989022382237825757019004497444745345 (-87679623116330472663/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_1_3 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2723700265683783538616487073360667920132122952537318369298945212404747850844616422186163862475291140495715766522516221306451322498997051564901502974955605797309074812949286367073806249560159209263942114182471281269044777215690286096699579574636673 (-273709697168468968317/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_1_4 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3796901300027654162110386294550874171505737477386348587487800273288422191680104382042035587993077433851831522293589052402182561038842441029077668217641358260527515968128893320097519084026992992899794810307042717830235365825655571767497049659011333 (-218657315284847733663/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_1_5 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3829814697409143423061914780542861068302168857166684771294854933027915214101801299689834563939084331852484733076846750244005549131222283642631025119069148966566794246365769358654172624430590961022517698407030648831643277879248004200075292179628162 (-2205527491358209281/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_1_6 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3826284999597257234481549360000737244590117988717537833334954340970933046117609358049597388619949627543545368473122584506428398826833768886089931665795575170709481693021975916848287487431530293828033038487022063048043045690766142089428783649042562 (-2203494750969977121/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_1_7 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3446008969991923808591686659910959855454354940395258845009338810718373501928433638418817120194911703939040133446462489727026644043074859451397041927658058605116536138813656112141724395550172144333616872613651574702781696983505768031390240611737729 (-1112420671391629589853/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_1_8 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3622923687047836897094309223259759156431513901087001302754756889013960154766669505333047307784326780809135225524973594260513575722770488322639332073503476616375161178778506767698168194418745592590545568652740520417633869245132249333227996942450818 (-2212821990917006012643/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_1_9 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 1675159762701867603158897015697830445753309614117054095391865762311014692386074997872839779035587543953139162791271390900364395302249253755246832142009627138334768596165598015198434412117164496775427317913350621397825631897492020426812564721303681 (-8969449927743267/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_1_10 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 1487696090531550684366655469735122315748423883825462247973915614764102981542198836579171118215826058771619384277417232381874066565580045510981404919454482926055707100280543930832573004884389170446579541461650021426517319178078907893151417935495430 (-56486412996196373097/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_1_11 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 1716990509369284220114896353732962620728051170575144132844654429639527819146972510522987856243712585610281220936469827544834324676077360125343211989661781523299323300947852279893614593916479719799408934766201781178164921185642380792830743748006148 (-1117170172294242141627/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p36_1 : ChartTree 37 7 :=
  .split 1 false
    (.split 2 true
      (.leaf leaf_Hlawka330_advB3Span2Cap64p36_1_0)
      (.split 2 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p36_1_1)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_1_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_1_3))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p36_1_4)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_1_5)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_1_6)))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p36_1_7)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_1_8)
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p36_1_9)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_1_10)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_1_11))))))

private theorem support_Hlawka330_advB3Span2Cap64p36_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p36_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p36_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p36_1_0.Valid model_Hlawka330_advB3Span2Cap64p36_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p36_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p36_1_1.Valid model_Hlawka330_advB3Span2Cap64p36_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p36_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p36_1_2.Valid model_Hlawka330_advB3Span2Cap64p36_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p36_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p36_1_3.Valid model_Hlawka330_advB3Span2Cap64p36_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p36_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p36_1_4.Valid model_Hlawka330_advB3Span2Cap64p36_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p36_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p36_1_5.Valid model_Hlawka330_advB3Span2Cap64p36_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p36_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p36_1_6.Valid model_Hlawka330_advB3Span2Cap64p36_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p36_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p36_1_7.Valid model_Hlawka330_advB3Span2Cap64p36_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p36_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_1_8_valid : leaf_Hlawka330_advB3Span2Cap64p36_1_8.Valid model_Hlawka330_advB3Span2Cap64p36_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p36_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_1_9_valid : leaf_Hlawka330_advB3Span2Cap64p36_1_9.Valid model_Hlawka330_advB3Span2Cap64p36_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p36_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_1_10_valid : leaf_Hlawka330_advB3Span2Cap64p36_1_10.Valid model_Hlawka330_advB3Span2Cap64p36_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p36_1_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_1_11_valid : leaf_Hlawka330_advB3Span2Cap64p36_1_11.Valid model_Hlawka330_advB3Span2Cap64p36_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p36_1_11 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p36_1 : tree_Hlawka330_advB3Span2Cap64p36_1.Valid model_Hlawka330_advB3Span2Cap64p36_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p36_1_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p36_1_1_valid,⟨leaf_Hlawka330_advB3Span2Cap64p36_1_2_valid,leaf_Hlawka330_advB3Span2Cap64p36_1_3_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p36_1_4_valid,⟨leaf_Hlawka330_advB3Span2Cap64p36_1_5_valid,leaf_Hlawka330_advB3Span2Cap64p36_1_6_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p36_1_7_valid,⟨leaf_Hlawka330_advB3Span2Cap64p36_1_8_valid,⟨leaf_Hlawka330_advB3Span2Cap64p36_1_9_valid,⟨leaf_Hlawka330_advB3Span2Cap64p36_1_10_valid,leaf_Hlawka330_advB3Span2Cap64p36_1_11_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p36_1.orders model_Hlawka330_advB3Span2Cap64p36_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p36_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p36_1.orders model_Hlawka330_advB3Span2Cap64p36_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p36_1.orders model_Hlawka330_advB3Span2Cap64p36_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p36_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p36_1_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_1_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_1_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_1_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_0_1_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p36_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p36_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p36_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p36_1.signs i (model_Hlawka330_advB3Span2Cap64p36_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p36_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p36_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p36_1 valid_Hlawka330_advB3Span2Cap64p36_1

private def model_Hlawka330_advB3Span2Cap64p36_2 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 140614460370316071798632012053208915976525757661153692476459742344219414747717838885170547392001385899771381677100671753644997341260108862197859091987327111 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p36_2_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3833795345743984231191633942155460124474689254680463555821984614744681755062058478307967957588081053292650763756558712913450493063553407198591251925730122923068059940180047701888848969022905989759754710830317885458394381046125583229512892336992290 (-1103909938269430161/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p36_2 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p36_2_0

private theorem support_Hlawka330_advB3Span2Cap64p36_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p36_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p36_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p36_2_0.Valid model_Hlawka330_advB3Span2Cap64p36_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p36_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p36_2 : tree_Hlawka330_advB3Span2Cap64p36_2.Valid model_Hlawka330_advB3Span2Cap64p36_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p36_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p36_2.orders model_Hlawka330_advB3Span2Cap64p36_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p36_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p36_2.orders model_Hlawka330_advB3Span2Cap64p36_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p36_2.orders model_Hlawka330_advB3Span2Cap64p36_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p36_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p36_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p36_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p36_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p36_2.signs i (model_Hlawka330_advB3Span2Cap64p36_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p36_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p36_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p36_2 valid_Hlawka330_advB3Span2Cap64p36_2

private def model_Hlawka330_advB3Span2Cap64p36_3 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p36_3_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3379124279111010086671358020866224411894066073983761644123597228247211770417710359916223775285441216070125758098679808034883155511573820935409430651841394834317371616345537332315277799900689404365683298701541160764983264502118354349062897978617857 (-559340165306896035167/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p36_3 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p36_3_0

private theorem support_Hlawka330_advB3Span2Cap64p36_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p36_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p36_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p36_3_0.Valid model_Hlawka330_advB3Span2Cap64p36_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p36_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p36_3 : tree_Hlawka330_advB3Span2Cap64p36_3.Valid model_Hlawka330_advB3Span2Cap64p36_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p36_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p36_3.orders model_Hlawka330_advB3Span2Cap64p36_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p36_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p36_3.orders model_Hlawka330_advB3Span2Cap64p36_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p36_3.orders model_Hlawka330_advB3Span2Cap64p36_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p36_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p36_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p36_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p36_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p36_3.signs i (model_Hlawka330_advB3Span2Cap64p36_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p36_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p36_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p36_3 valid_Hlawka330_advB3Span2Cap64p36_3

private def model_Hlawka330_advB3Span2Cap64p36_4 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p36_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3625935858380164465022585398850701506838979933911143460173627079310448152540687158206162154539344192337886089367088673772566147333623356356360767212633553349105715916379082249854756344752933680847055999558296880334548625810893408387017584378810369 (-1118680335246692435883/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p36_4 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p36_4_0

private theorem support_Hlawka330_advB3Span2Cap64p36_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p36_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p36_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p36_4_0.Valid model_Hlawka330_advB3Span2Cap64p36_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p36_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p36_4 : tree_Hlawka330_advB3Span2Cap64p36_4.Valid model_Hlawka330_advB3Span2Cap64p36_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p36_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p36_4.orders model_Hlawka330_advB3Span2Cap64p36_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p36_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p36_4.orders model_Hlawka330_advB3Span2Cap64p36_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p36_4.orders model_Hlawka330_advB3Span2Cap64p36_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p36_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p36_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p36_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p36_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p36_4.signs i (model_Hlawka330_advB3Span2Cap64p36_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p36_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p36_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p36_4 valid_Hlawka330_advB3Span2Cap64p36_4

private def model_Hlawka330_advB3Span2Cap64p36_5 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p36_5_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2213400064438733172430956455765155425682281221751290496716022955593264474462715368849052873545364492177811066569594984048135956204312204141106034450864972072430207664764581344177106883512668515171226147876574342648252791738928401565689978604032034 (-279670083413724822837/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p36_5 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p36_5_0

private theorem support_Hlawka330_advB3Span2Cap64p36_5 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p36_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p36_5_0_valid : leaf_Hlawka330_advB3Span2Cap64p36_5_0.Valid model_Hlawka330_advB3Span2Cap64p36_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p36_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p36_5 : tree_Hlawka330_advB3Span2Cap64p36_5.Valid model_Hlawka330_advB3Span2Cap64p36_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p36_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p36_5.orders model_Hlawka330_advB3Span2Cap64p36_5.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p36_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p36_5.orders model_Hlawka330_advB3Span2Cap64p36_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p36_5.orders model_Hlawka330_advB3Span2Cap64p36_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p36_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p36_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p36_5.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p36_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p36_5.signs i (model_Hlawka330_advB3Span2Cap64p36_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p36_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p36_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p36_5 valid_Hlawka330_advB3Span2Cap64p36_5

private def model_Hlawka330_advB3Span2Cap64p36_6 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p36_6_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2213400064438733172430956455765155425682281221751290496716022955593264474462715368849052873545364492177811066569594984048135956204312204141106034450864972072430207664764581344177106883512668515171226147876574342648252791738928401565689978604032034 (-1118680327746692435883/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p36_6 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p36_6_0

private theorem support_Hlawka330_advB3Span2Cap64p36_6 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p36_6.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p36_6_0_valid : leaf_Hlawka330_advB3Span2Cap64p36_6_0.Valid model_Hlawka330_advB3Span2Cap64p36_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p36_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p36_6 : tree_Hlawka330_advB3Span2Cap64p36_6.Valid model_Hlawka330_advB3Span2Cap64p36_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p36_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_6 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p36_6.orders model_Hlawka330_advB3Span2Cap64p36_6.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p36_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p36_6.orders model_Hlawka330_advB3Span2Cap64p36_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p36_6.orders model_Hlawka330_advB3Span2Cap64p36_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p36_6.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p36_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p36_6.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p36_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p36_6.signs i (model_Hlawka330_advB3Span2Cap64p36_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p36_6 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p36_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p36_6 valid_Hlawka330_advB3Span2Cap64p36_6
private def model_Hlawka330_advB3Span2Cap64p36_7 : ChartReplay 64 98 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 67318323352702532472364422048645013755629989474640014384058896157068904535109741591609152881388766889076412921340633451027083581408384818493551962475756230954487306270540212373885254919792488656592196698286357207247403992556783911562718453917039015819085044114765063389058446212997757289345590533662210966967685309496837010860622607802181352586656776698230920510507815121670438194113462079095468533651447817464112448552273123945542971543088255937640617940889032602181023142151704626318610666824771245378611785015687864314734730033267219112232263594690557580109835053602420487413591338305953709906911537527746738124404287480646810903407383133783312543087757131309714839744147038723613958032867422548080566092290383173857104034411716298349703677098715044474763556587732765756059585172017299554177675152874860615904575191358939928532710731069493533422618604200870336788071249434041331637783077515227110636657464368850765917923444616225709393554984991142172970490481879106976369610145747482540442191437178544557354093111965559524205902799162978769023517246637095936823246232476243383309317598785699695215757138290723839149709477626219426309673985700208471455847632587578562844891825202489811018836966591500547662927954460793765054980010478261863512523580728587922122346989713450500399531154696203114683089940434246483027844043458947462562350082928571777853136321921809416288724664386032874752166584197802733108253748189356869086894490367782096393641484758350866273209801848121476636882926115754675755020175949735239756249922963714220068236407407630529653166306031772931988666657787078027890814484803912109536696330323370607389377685477107869682406639181439345106171024844147550466707752141640512228087921691383931543033466785303919715849842466186406555280215580225232039243635443777952678323558042960380175482601398024849337731060645710513145323238287446893639589256203663480315796282814222042851627536676876042262504791278892563190457393401949451221889055149458055916334560702607741275745240909513669117128015116907131770866114946551305690527768642013366786189082644648915740603125272132474800066753746154959096557224616399765681041157529634594277824492262522542399136685880339520570974985361018728225630146434890656521513650788317947186237299269712951440666405096588826914471096915072615039120308940898236562189465795179355982727078180746238910993945153664088172962033505059806553455970783294302791734165316911880826046448156172744837883295600321306903919362801508561622001638378661063215328541795229664919449429044222935843887754878539424 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p36_1_0,cap_Hlawka330_advB3Span2Cap64p36_0_1,cap_Hlawka330_advB3Span2Cap64p36_1_4,cap_Hlawka330_advB3Span2Cap64p36_0_0,cap_Hlawka330_advB3Span2Cap64p36_1_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p36_7_0 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 3700341236039562212309081507414385155453442826209334348761750266492338117488170397116985228681056088086636110031215458434081073959376989754513884884758566079943105924270427996329000609941713444654503492157943615675254313365228230168584198146003073 (-11279923249828343403/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_1 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 2385400819514653605470404996148404456828227122787795444059304192000636447251291123286788988864320560618108855045809261674010685701915665566912557950494605086615433988979181197484952083456898942296215086998330845239669216415557143415902689933144193 (-111956879268670516977/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_2 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 2407986582557660888580739804546493235286716870967925230045991867072906186270470741588822581795874439837773595308395405029441589748863084914603629275070897338536831207966273527949378500181156909119923978441628103346817639160756548007323962877104257 (-552512938761214643469/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_3 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 1825760541285783798103086377985398975155395238343693579945463279611028926042841691774856729958476042234563781647128100585319928990570188156387312670303409455862885169831729830064927104438983930115411490747938802774584386666920802370377507820982401 (-2256405740589751562619/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_4 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 2214557069130563326572034399149405857017666967753140374038891133515867584614793169925312668285378483619851230740120527936579554145845961898893566656828078303628867350406638009865221615854501505077957245271585601200306317549631827196782958344265857 (-441934013348727394293/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_5 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 2354208629405582548531386109861579080762046763014049190964940749497073215782957096101486238888130578186999034309356234037593330137703395560682762314581157021967818314492173123478408987506788829676542275082800800539759856526715337634709087185428609 (-1104138551951070000819/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_6 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 1992801153172376308515779870999798839895392655682612964645211706376527130858955097372699150110459061550833909994039101806400011618172229343492059431075956689187407023191918726372306903127442409949966902574791518959826052689140979558981855205785857 (-1127148110827657399383/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_7 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 1360551302967995757641668133203967329016440267640345887906794917574635757627383637048807896539045849363465077071157036711810858224549478561211481211257065113604651041694018825015329682986506028461788482165572649097427013029555476472814476416327937 (-557695036432973882499/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_8 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 2319003805329938764671102600235806606235663936076458484398559504289359656114640948099304686219787696630634290871850379717468919492207300281196184941770555548019454397927461641051928492668871974873459038530888494384106689120718519250564009166221441 (-2214733572285485663421/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_9 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 2322560409621938817737506036574422573955095134974793912265576007435830014333671310054121759940886018767085430318683631489601211869680557147712634396423898141697365697071209064358142429561364597858707693741436004093499703657517144496100981538259202 (-274539351821855041059/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_10 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 1400353410431933988630340909391285958979301729899039643271043990283231559289582715502513373479896225277639143167732416526900370729957114887528143851776626364839718698684583651491826232116952364619044104309595872478686819802271389324986155905147137 (-45270355598502477243/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_11 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 1861857602995796416993786830118829587171960300274723196884819823964855640180465342990618391848111657717232974876322175078939036677479221116438085413432715191247717479380235619628547371019116628132602710567244440801626935001537151553479208312574210 (-2251339423650097655259/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_12 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 2690689088121899184710683616132212101817609834025258286394020652079649053028519584570372376330510918831671340430552149529966581938879530698921131550295161746795497307313884120468522452154991308710613413360505090934936226719252887544318615629361410 (-2236684401378831189/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_13 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 1882247271113493666426623276242834164015681665954030962548493646277623441427345356766530281274505708780083845563797019521221630174496207376200757860310742069530519249054488739385511832924289613279298539960158809308425648979980742147916005104587010 (-1124535199698726932307/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_14 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 1597762035424920831976027314942975069649723630141477817997389740271157916193464241344028440207339244057680714445019997283092775062604823040061363503913140698433592176486547207447280966219701528413150861429525928736612215410823301929128054214258946 (-2244679419266718209739/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_15 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 1374101854360587915341089036014826437093475065312894792534393121295611221555595819420756815107528076293421981215665862685599827123384997298709827303689631462177607235319609418710747084733746945876430231815030737576438589237794653973915465715933441 (-561208127248637488353/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_16 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 1630709293817201947883445172573261247823932510714061349247594941344900727942348328334655805101977470064913324773279195957166720962945128851785809432891562748843643780284157347084373115100779087230233425051270151200046005217721206968662683997774081 (-560964533997931652241/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_17 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 1111550869820454336595277465975445143016077136861918973088697111170182888920936015008202491983233372667926942740565419294045869352787559006103191134595856045413532393247586817082505510095284730597387632516881688610813616915351018536110087450108161 (-282756525232740814293/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_18 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 1295982496849801879395488790388688646979355892674274264427524227713423311431374961798694025417220539408124968040863052456004194626929526976975054726647948584054983367221678518864545423764383201820180972261232957679975481951321013900734800974962946 (-2256550435673667240261/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_19 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 1538708146087484031075035114455576710539527232100893490133395147102801803133876885531809232285680000926851872447731532238845696536141559524631443933476575085794851001472257720658914457265300532345744203925002845272011442453311732915942917465989378 (-1125256699438617951399/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_20 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 1395162048632760350026401813397298421324379461151439370851502579661458240561929493722949976886088555511616188763462372407396341964585149829615637395599974021042033229654756127127936991055834181329467490199514944077403149734969824858034336307581186 (-141200163605748925353/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_7_21 : ReplayLeaf 98 5 := (decodeReplayLeaf 16 1349568249695238199762813901856867512527426311745923575844167040571998644960675041052422178318532886473349500293898314513770030149453961363683206370503346001321645833784819015023708622913017449895378515482852530012328849223391189046572979175211266 (-282243595623101187051/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p36_7 : ChartTree 98 5 :=
  .split 0 false
    (.split 2 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_0)
      (.split 2 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_1)
          (.split 1 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_2)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_3)))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_4)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_5))))
    (.split 2 false
      (.split 0 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_6)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_7))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_8)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_9)))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_10)
          (.split 1 false
            (.split 1 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_11)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_12))
            (.split 1 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_13)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_14))))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_15)
            (.split 1 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_16)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_17)))
          (.split 1 false
            (.split 1 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_18)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_19))
            (.split 1 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_20)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_7_21))))))

private theorem support_Hlawka330_advB3Span2Cap64p36_7 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p36_7.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_0_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_0.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p36_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_1_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_1.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p36_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_2_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_2.Valid model_Hlawka330_advB3Span2Cap64p36_7 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p36_7_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_3_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_3.Valid model_Hlawka330_advB3Span2Cap64p36_7 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p36_7_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_4_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_4.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p36_7_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_5_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_5.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p36_7_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_6_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_6.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p36_7_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_7_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_7.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p36_7_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_8_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_8.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p36_7_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_9_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_9.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p36_7_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_10_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_10.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p36_7_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_11_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_11.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p36_7_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_12_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_12.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p36_7_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_13_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_13.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p36_7_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_14_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_14.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p36_7_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_15_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_15.Valid model_Hlawka330_advB3Span2Cap64p36_7 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p36_7_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_16_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_16.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p36_7_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_17_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_17.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p36_7_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_18_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_18.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p36_7_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_19_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_19.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p36_7_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_20_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_20.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p36_7_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_7_21_valid : leaf_Hlawka330_advB3Span2Cap64p36_7_21.Valid model_Hlawka330_advB3Span2Cap64p36_7 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p36_7_21 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p36_7 : tree_Hlawka330_advB3Span2Cap64p36_7.Valid model_Hlawka330_advB3Span2Cap64p36_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p36_7_0_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p36_7_1_valid,⟨leaf_Hlawka330_advB3Span2Cap64p36_7_2_valid,leaf_Hlawka330_advB3Span2Cap64p36_7_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p36_7_4_valid,leaf_Hlawka330_advB3Span2Cap64p36_7_5_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p36_7_6_valid,leaf_Hlawka330_advB3Span2Cap64p36_7_7_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p36_7_8_valid,leaf_Hlawka330_advB3Span2Cap64p36_7_9_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p36_7_10_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p36_7_11_valid,leaf_Hlawka330_advB3Span2Cap64p36_7_12_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p36_7_13_valid,leaf_Hlawka330_advB3Span2Cap64p36_7_14_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p36_7_15_valid,⟨leaf_Hlawka330_advB3Span2Cap64p36_7_16_valid,leaf_Hlawka330_advB3Span2Cap64p36_7_17_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p36_7_18_valid,leaf_Hlawka330_advB3Span2Cap64p36_7_19_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p36_7_20_valid,leaf_Hlawka330_advB3Span2Cap64p36_7_21_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_7 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p36_7.orders model_Hlawka330_advB3Span2Cap64p36_7.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p36_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p36_7.orders model_Hlawka330_advB3Span2Cap64p36_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p36_7.orders model_Hlawka330_advB3Span2Cap64p36_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p36_7.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p36_1_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_1_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_1_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p36_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p36_7.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p36_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p36_7.signs i (model_Hlawka330_advB3Span2Cap64p36_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p36_7 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p36_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p36_7 valid_Hlawka330_advB3Span2Cap64p36_7
private def cap_Hlawka330_advB3Span2Cap64p36_8_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p36_8_1_valid : cap_Hlawka330_advB3Span2Cap64p36_8_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p36_8_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p36_8_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3641922310739/5000000000000:ℚ),(37710701/100000000:ℚ),(26596373/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p36_8_6_valid : cap_Hlawka330_advB3Span2Cap64p36_8_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p36_8_6) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1853238709889/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1853238709889/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p36_8_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2911807585739/5000000000000:ℚ),(2098269/6250000:ℚ),(4882503/10000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p36_8_7_valid : cap_Hlawka330_advB3Span2Cap64p36_8_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p36_8_7) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1853238709889/5000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1853238709889/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p36_8 : ChartReplay 64 92 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 312876495943104268896946121735267328802730533886728526910022615437556390297693370051188707599375292457761761626806379870069443748014153173393941423934714093081921176130247042837706237815233503409750177923812813974594015176242512512552197171353544419994582641204260323063353005997777657724266443262473823980638244431409635686730527388777581327303676484291721302802541409212995420292494567388946961319622610785116319124727926464283529961321888273269732803030075944733945246394389466066640047236006773886198478999139060287275391656882712385452662790332972119911717371733721245315017321901449216897773712499704928179003113025482505691076920738637225345569548987500371141355266028489729569381659700302887324513313035017988939376815761074292666012266622163762477831588813691681141487365514985486872420566603129368574939546226371912698674927336633220313172457396877900422843094954872313303407908082259932551039084458622919693921188220403819300254607953059793230180302450938512093412188862506736096099827812611825549886335945968030084438715581105397483728313670582000676951069038688615316110673963221490485110770263599892403030298843733543304956486937445475615598371582326832958702495193029270772460317341981645700512879610809118748341339549900978700760683971716828822000901673393161397528381620741251195258171506174659727994901911716832762068817176884840181666476564371578246540171158200755602858614127736758752942744071549543633036274140627249799418868007822433542897171271387569568254947710736785750541286084792789241457087638328269176464637342307764418846425777408527221560118970728834753744939415144382993506269925864946740837655431920935247914217622649436122891664666281232271880358399486556536819730420751220766531360257620530349964067289886422752358462458797601427892922814225954154933615621624412519380591347980744377393355732750167107923792133901589961557783273737819281419939753135993188966800891869847653402237504140564738311259544080674928903897695323179059687587326369500556739953979370200364563174429943972960954741650424921256592047081324049715825825496803858654284912771726135471939953904594571426772783472839020549270460835940162294017147857980662117709097027259112250894223898962372305848559524839982400090666744144506575944359666562215386191515602794551557520849155848898982973596255329817540127830449396461941479673410591982996966487043231614470276383648871297926190685 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p36_1_0,cap_Hlawka330_advB3Span2Cap64p36_8_1,cap_Hlawka330_advB3Span2Cap64p36_0_1,cap_Hlawka330_advB3Span2Cap64p36_1_4,cap_Hlawka330_advB3Span2Cap64p36_0_0,cap_Hlawka330_advB3Span2Cap64p36_1_2,cap_Hlawka330_advB3Span2Cap64p36_8_6,cap_Hlawka330_advB3Span2Cap64p36_8_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p36_8_0 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3809787159778401292280802298564925788560211340827986267669506786052101287143350550345422249647156529290495745847035611831835110516632573440690017495547684879072295099132451924347844956406152312023962318061003367071076534951423407963946204263059585 (-109699694176613516193/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_1 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3288901173057977539895596950533984095826713128448049645418947414010700243175104212303578585536602680450489598402869236177566889472810616861120163731017333480702391133639390047854204254404488886280812013523339828665766847423663335009757690573357313 (-225821878634362054431/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_2 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3295300357112100695368105590084818365651852998719954817604393002108450275411440562006768093094931247799995173945304654464762824048645221980371946345026293108038220734720752666692676807517497467954333193557592361542304477607060317396564570981113991 (-27488947861207581189/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_3 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 2401097117114201459438621155862041112521551437321347448916305491644503580033766870845385859440511131630104126038441404553290096032711285659990132181451436913897599274956675657347672107173198023469656130963662280356301700288002938087285720238248451 (-1129808789343580565919/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_4 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3827090370715479175363999518814025908873433305714225765975072004418944046530954887161181095635207027942406614051226106486350922775091799845868976403339028314747388788003918180419333496099966392337679264228340410818752889654854523242555227807301762 (-2203958556617285649/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_5 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 2307949956497694188014449125792455813038790103103741878570001646820453337904183332566790890884818156331308653379354000694865803293862782356045167834149478906665502213724551953579439420494925781473661724389749059708070464099174543720900639067881601 (-1119932658361757162991/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_6 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 1846644475973318513334899583829683355034851428126570201217108692298165421566543606499637649069425448153764061349261786912992516690898682153267339351980292923249418622632666657869301693741748001661884145056324921415939919803600186457211789653311617 (-2228734804013897750409/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_7 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 1717701017563425466199581038430221579276344546991776663747427136975936461234607020398833456686825017999309235123190083170714751210687503640773407261803905031755038300254253227825688365593077606990952125280590684012191407009745326356327065635635459 (-45155962337926855029/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_8 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 1865593201800229257847056441633844102117334017594931540047145143979674192340727702322647763912605226026148114326165616444119376716066805110191360339315385973864488347505038876908129259380277841687307712912361833071419304550301267688521268123426949 (-220980223007400950079/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_9 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 1866468899633172302151928612319404664325178049879742956656428465546001853490056306135300258414160486538646663866132699347448090614128732861498027763382902397812721707454817773204116055265191530051420073878361634641653472993842958746214734489194629 (-13803384974018485581/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_10 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3432281273419026693602006375314879216283539455815279737473208426848990268388554323668539035046700565816240784251111558090665040050849341633673539813864466000986502525698381368669209018626932107652632149912506484713170077865574170156616846349029505 (-1109673580975858514811/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_11 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 1750747124060288016625777699811770393608843785659769957089509676877284736852404163178135213690274947245952862860856430905110460146577981430918785467094182079814444716137817850512391438458624827391867932633918588719879812251632523170200235725009031 (-1126715744961710544393/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_12 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 2998452674758831548526038213152056534349977570009170837215157606467719052728929393682297507453039090793198063416257447564322045672061244125987497887795090043593486458656553316670159646557512493102382695556597441460750456092406964062615622630396039 (-2245758393051884699211/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_13 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 2305369539099895189717366496295322275751447773998400387501662226208194644436684644513527289456244051152081914069438669942115386016685260673933167209531055891092095784236764783003754620557915129056207382290038012396573060281173568503707574272880900 (-2252165980085001349719/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_14 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 2753316225740487052669057170669319713329257703749716258217545913007899996747419743075695885514250250089457574039105495845239581274721221603993716574050310872807568594474593809439167851776212768433962490141614279190045722798315238294652587812806785 (-22311081488514781137/5000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_15 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 1218168331233976383875638501125850546641646429709793393948493320043044777485854756981772911287002862997385645056409649935923566632235282610036298170603082360387964235034092609781465133440632623773392850719065519658089302935165599627688700945481986 (-452112151462898476833/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_16 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 1447519115631213404016720930080461178932651986183062432853024265239424791034470546537142151050350430537049416398038680566771053294341277558381068195708549241279426770122078758619342571378671768782790474587140255565283328262247282614267832021946627 (-2247029098221289516041/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_17 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 1499857142322828743944957405443224523239630646158474369731045480358627250217523593015285447674927015996303353638885451824549530763666306409030496254451744763837518788294066091474698591326449984256020139815260068578474006448146176883763378024853764 (-451397430931230874401/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_18 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 1136688138167430454943583159315941216860916611882209324332365777986525281852506402987771146274647567732824573006495721076285716028828252744527463029419852235308624986702788300289011087900323562121812845835161517145804907817922416321080888676425986 (-9026060843436363/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_19 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 492472926767217226711757484814825603850273361057575541004760817508508664122732965522571259215105207909530036285425540809610598160027617315908722854987562920609698028883462108464452568154948706647534976560087494303564852024839051949721303831691393 (-442409016667683547521/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_20 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 1479433977851378976882133020678194484116340206170954963031299439987340509707554586399826721654002061096703685721879150811948341623785244217333128207840683632754041171160645671573129762792955574075175914367847979161494434786658996477938592572133506 (-2250426412100589547671/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p36_8_21 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 1352057033988448396027256931825554868664726167263838873397015244314780499266127397427709200542048241576951302410811515612195042390000508853474419757016888084716155997931540691303701674904565292261200160454092994549440486334060251786758787929530627 (-4511709985577241573/1000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p36_8 : ChartTree 92 8 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_1))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_2)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_4))))
    (.split 1 false
      (.split 2 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_5)
          (.split 0 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_6)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_7)))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_8)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_9)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_10)
          (.split 2 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_11)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_12)))
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_13)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_14))
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_15)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_16)))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_17)
              (.split 2 true
                (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_18)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_19)))
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_20)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p36_8_21))))))

private theorem support_Hlawka330_advB3Span2Cap64p36_8 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p36_8.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_0_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_0.Valid model_Hlawka330_advB3Span2Cap64p36_8 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p36_8_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_1_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_1.Valid model_Hlawka330_advB3Span2Cap64p36_8 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p36_8_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_2_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_2.Valid model_Hlawka330_advB3Span2Cap64p36_8 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p36_8_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_3_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_3.Valid model_Hlawka330_advB3Span2Cap64p36_8 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p36_8_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_4_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_4.Valid model_Hlawka330_advB3Span2Cap64p36_8 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p36_8_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_5_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_5.Valid model_Hlawka330_advB3Span2Cap64p36_8 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p36_8_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_6_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_6.Valid model_Hlawka330_advB3Span2Cap64p36_8 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p36_8_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_7_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_7.Valid model_Hlawka330_advB3Span2Cap64p36_8 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p36_8_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_8_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_8.Valid model_Hlawka330_advB3Span2Cap64p36_8 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p36_8_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_9_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_9.Valid model_Hlawka330_advB3Span2Cap64p36_8 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p36_8_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_10_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_10.Valid model_Hlawka330_advB3Span2Cap64p36_8 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p36_8_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_11_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_11.Valid model_Hlawka330_advB3Span2Cap64p36_8 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p36_8_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_12_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_12.Valid model_Hlawka330_advB3Span2Cap64p36_8 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p36_8_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_13_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_13.Valid model_Hlawka330_advB3Span2Cap64p36_8 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p36_8_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_14_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_14.Valid model_Hlawka330_advB3Span2Cap64p36_8 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p36_8_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_15_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_15.Valid model_Hlawka330_advB3Span2Cap64p36_8 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p36_8_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_16_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_16.Valid model_Hlawka330_advB3Span2Cap64p36_8 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p36_8_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_17_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_17.Valid model_Hlawka330_advB3Span2Cap64p36_8 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p36_8_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_18_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_18.Valid model_Hlawka330_advB3Span2Cap64p36_8 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p36_8_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_19_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_19.Valid model_Hlawka330_advB3Span2Cap64p36_8 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p36_8_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_20_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_20.Valid model_Hlawka330_advB3Span2Cap64p36_8 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p36_8_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p36_8_21_valid : leaf_Hlawka330_advB3Span2Cap64p36_8_21.Valid model_Hlawka330_advB3Span2Cap64p36_8 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p36_8) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p36_8_21 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p36_8 : tree_Hlawka330_advB3Span2Cap64p36_8.Valid model_Hlawka330_advB3Span2Cap64p36_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p36_8_0_valid,leaf_Hlawka330_advB3Span2Cap64p36_8_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p36_8_2_valid,⟨leaf_Hlawka330_advB3Span2Cap64p36_8_3_valid,leaf_Hlawka330_advB3Span2Cap64p36_8_4_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p36_8_5_valid,⟨leaf_Hlawka330_advB3Span2Cap64p36_8_6_valid,leaf_Hlawka330_advB3Span2Cap64p36_8_7_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p36_8_8_valid,leaf_Hlawka330_advB3Span2Cap64p36_8_9_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p36_8_10_valid,⟨leaf_Hlawka330_advB3Span2Cap64p36_8_11_valid,leaf_Hlawka330_advB3Span2Cap64p36_8_12_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p36_8_13_valid,leaf_Hlawka330_advB3Span2Cap64p36_8_14_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p36_8_15_valid,leaf_Hlawka330_advB3Span2Cap64p36_8_16_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p36_8_17_valid,⟨leaf_Hlawka330_advB3Span2Cap64p36_8_18_valid,leaf_Hlawka330_advB3Span2Cap64p36_8_19_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p36_8_20_valid,leaf_Hlawka330_advB3Span2Cap64p36_8_21_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_8 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p36_8.orders model_Hlawka330_advB3Span2Cap64p36_8.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p36_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p36_8.orders model_Hlawka330_advB3Span2Cap64p36_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p36_8.orders model_Hlawka330_advB3Span2Cap64p36_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p36_8.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p36_1_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_8_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_1_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_8_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p36_8_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p36_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p36_8.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p36_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p36_8.signs i (model_Hlawka330_advB3Span2Cap64p36_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p36_8 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p36_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p36_8 valid_Hlawka330_advB3Span2Cap64p36_8
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 9) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 9 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 9 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,true],![true,true,false]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![true,false,true]],![![true,true,true],![false,true,true],![true,false,false]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,false,false]],![![true,true,true],![false,true,true],![true,true,true]],![![true,true,true],![false,true,true],![false,true,true]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p36_8 p ha hb X h

#print axioms solution
