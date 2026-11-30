-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p37
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:06:21.957134+00:00
-- url     : https://prove2.me/submissions/6ff5f184-4ad7-4472-8028-30fa45497243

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

private def model_Hlawka330_advB3Span2Cap64p37_0 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1820747965558332643876854993130418425395406851135495518471280178463076664035888054367111542339532671776381544203036726978191430309 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_0_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3797970422373013461524597274240233627728138838791663392787171729946889780927235732281559667217935408711644407351396620743134386583551252233157601532382632066452921837323307865738566738341248594885845489291377585034569471205044931316124352380809259 (-273398603026479741/62500000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_0 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p37_0_0

private theorem support_Hlawka330_advB3Span2Cap64p37_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_0_0.Valid model_Hlawka330_advB3Span2Cap64p37_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_0) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p37_0_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_0 : tree_Hlawka330_advB3Span2Cap64p37_0.Valid model_Hlawka330_advB3Span2Cap64p37_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p37_0_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_0.orders model_Hlawka330_advB3Span2Cap64p37_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_0.orders model_Hlawka330_advB3Span2Cap64p37_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_0.orders model_Hlawka330_advB3Span2Cap64p37_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p37_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_0.signs i (model_Hlawka330_advB3Span2Cap64p37_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_0 valid_Hlawka330_advB3Span2Cap64p37_0

private def model_Hlawka330_advB3Span2Cap64p37_1 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 21349834310551953589596370769373873095608667394567054855749020239495112265191800032459899381828069637743 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_1_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3851581466788819201800050611239565592382979638504683302523491813774754851547536808623187452808069208263253631270494192554143992792206929347664582257309313531032944381459937693243459520037324688363875672805218716523238010017800851997922625471918115 (-1129521537962050860741/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_1 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p37_1_0

private theorem support_Hlawka330_advB3Span2Cap64p37_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_1_0.Valid model_Hlawka330_advB3Span2Cap64p37_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p37_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_1 : tree_Hlawka330_advB3Span2Cap64p37_1.Valid model_Hlawka330_advB3Span2Cap64p37_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p37_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_1.orders model_Hlawka330_advB3Span2Cap64p37_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_1.orders model_Hlawka330_advB3Span2Cap64p37_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_1.orders model_Hlawka330_advB3Span2Cap64p37_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p37_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_1.signs i (model_Hlawka330_advB3Span2Cap64p37_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_1 valid_Hlawka330_advB3Span2Cap64p37_1

private def model_Hlawka330_advB3Span2Cap64p37_2 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_2_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3393126301965184853431314445501173093649429436863802987695984823773548418795491859825029702124671515390329838199730464389833355002415937226143459648554091313851474996347986942394217900732851206911010786654766196077505403321706098119897111572623403 (-563236338016816387479/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_2 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p37_2_0

private theorem support_Hlawka330_advB3Span2Cap64p37_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_2_0.Valid model_Hlawka330_advB3Span2Cap64p37_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p37_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_2 : tree_Hlawka330_advB3Span2Cap64p37_2.Valid model_Hlawka330_advB3Span2Cap64p37_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p37_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_2.orders model_Hlawka330_advB3Span2Cap64p37_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_2.orders model_Hlawka330_advB3Span2Cap64p37_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_2.orders model_Hlawka330_advB3Span2Cap64p37_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p37_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_2.signs i (model_Hlawka330_advB3Span2Cap64p37_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_2 valid_Hlawka330_advB3Span2Cap64p37_2

private def model_Hlawka330_advB3Span2Cap64p37_3 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_3_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3427225017052912488757469837004894301060762079040731987901971933470817307719937636280443344505768134860397550981868577810437403986975536750311653560162853867792766089290708902399649615928945041711838918631377253709033854847790159749662084427513899 (-1126819705351970731377/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_3 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p37_3_0

private theorem support_Hlawka330_advB3Span2Cap64p37_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_3_0.Valid model_Hlawka330_advB3Span2Cap64p37_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p37_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_3 : tree_Hlawka330_advB3Span2Cap64p37_3.Valid model_Hlawka330_advB3Span2Cap64p37_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p37_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_3.orders model_Hlawka330_advB3Span2Cap64p37_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_3.orders model_Hlawka330_advB3Span2Cap64p37_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_3.orders model_Hlawka330_advB3Span2Cap64p37_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p37_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_3.signs i (model_Hlawka330_advB3Span2Cap64p37_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_3 valid_Hlawka330_advB3Span2Cap64p37_3

private def model_Hlawka330_advB3Span2Cap64p37_4 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3681750942035350047567830216520584815219666483510664089282286340934644793994143573914025624095517620742065650105836324593947415694389526860119662280592798898441486393984658102669919620696508512392790724317928249030719803627105670346051482676011009 (-281618170190499023497/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_4 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p37_4_0

private theorem support_Hlawka330_advB3Span2Cap64p37_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_4_0.Valid model_Hlawka330_advB3Span2Cap64p37_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p37_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_4 : tree_Hlawka330_advB3Span2Cap64p37_4.Valid model_Hlawka330_advB3Span2Cap64p37_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p37_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_4.orders model_Hlawka330_advB3Span2Cap64p37_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_4.orders model_Hlawka330_advB3Span2Cap64p37_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_4.orders model_Hlawka330_advB3Span2Cap64p37_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p37_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_4.signs i (model_Hlawka330_advB3Span2Cap64p37_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_4 valid_Hlawka330_advB3Span2Cap64p37_4

private def model_Hlawka330_advB3Span2Cap64p37_5 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_5_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3527136201091360155966019104376709305018892779333313177734237432812481404414340926386443330973194646544370471095289569697885976579971467607959153875062655204195297820044017048028513556228966823101128303486555413055787920381890982602037438207983650 (-281618171440499023497/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_5 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p37_5_0

private theorem support_Hlawka330_advB3Span2Cap64p37_5 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_5_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_5_0.Valid model_Hlawka330_advB3Span2Cap64p37_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p37_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_5 : tree_Hlawka330_advB3Span2Cap64p37_5.Valid model_Hlawka330_advB3Span2Cap64p37_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p37_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_5.orders model_Hlawka330_advB3Span2Cap64p37_5.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_5.orders model_Hlawka330_advB3Span2Cap64p37_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_5.orders model_Hlawka330_advB3Span2Cap64p37_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p37_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_5.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_5.signs i (model_Hlawka330_advB3Span2Cap64p37_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_5 valid_Hlawka330_advB3Span2Cap64p37_5
private def cap_Hlawka330_advB3Span2Cap64p37_6_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p37_6_0_valid : cap_Hlawka330_advB3Span2Cap64p37_6_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p37_6_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p37_6_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p37_6_1_valid : cap_Hlawka330_advB3Span2Cap64p37_6_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p37_6_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p37_6_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p37_6_2_valid : cap_Hlawka330_advB3Span2Cap64p37_6_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p37_6_2) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p37_6_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p37_6_3_valid : cap_Hlawka330_advB3Span2Cap64p37_6_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p37_6_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p37_6_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p37_6_4_valid : cap_Hlawka330_advB3Span2Cap64p37_6_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p37_6_4) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p37_6_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p37_6_5_valid : cap_Hlawka330_advB3Span2Cap64p37_6_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p37_6_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p37_6_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p37_6_6_valid : cap_Hlawka330_advB3Span2Cap64p37_6_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p37_6_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p37_6 : ChartReplay 64 35 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 283231410611741746846131771980730482473778872974207309913764247371694429239744938342101682886109415162319330667038979536843581758138293884942242129253043294417854035846831025758612936929078570391904853756189347891113306477799229610955340089106096527948627950363238823356143682769577191082045185313783046306735808429198593389352429826626670381020616051617877242957065451262898979655398041934118267351478580208620434565639452901968472870042427929612742133182104588900864082343132599553717022764119196523499294561592883459290403486276185576919169232956647591487544090072412221760074249464335685527495562596631752897885685102376652792892284628019378230243987648004294189724432836551730909932853841099790112442820765521035869039207732869355991972382492598259952813156819128734294134325290240161026581194181974901164288211856646893547570069178374369656592512550991999839280556775283505626203320013983073955411 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p37_6_0,cap_Hlawka330_advB3Span2Cap64p37_6_1,cap_Hlawka330_advB3Span2Cap64p37_6_2,cap_Hlawka330_advB3Span2Cap64p37_6_3,cap_Hlawka330_advB3Span2Cap64p37_6_4,cap_Hlawka330_advB3Span2Cap64p37_6_5,cap_Hlawka330_advB3Span2Cap64p37_6_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_6_0 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 2489317344378888550980073744862976219702733380286307720340856466047002650064693644332911281772121540496899629150824415420995088667107668210053248303633862021910750494708323968048641719190126969775686328402312748084319027548768304327066323206664321 (-1130710781903033957229/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_6_1 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 1805429114106648400279804222215541248355991288560519703177180968556770118060198584685253324581594395843725233147692577084340655336997349603273637567144960414862035551441871318189054965428795218744043962818829768902716817225622796067288849135218946 (-2244417193957330999107/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_6_2 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 1784768740231135024704058934713546619209683161134516437772006996732118404852202362089251744054564786523198013511234641938554215373663733324491527455553959353708545751573482857772856449994067290116951961892082042873528145662486678332602247858364676 (-282745787830139123883/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_6_3 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 1357162154397827407300376104070308181571270977252094789295208910795279781537665044389221591925878999154798549026083503327506186436635402307680730488843780839408470832752022791057168010209152822855352939389743334608932993084657577535446212640678146 (-2244055726971510824373/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_6_4 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 1229923441599721962972109004159519710066777141314154066442384810221117556237179398427001334589116880656039397617080312914528628130942927119866923075197061956204169830347720183670950356762037512861788201353569832128295768170806659319436683266523396 (-1128563264768372768079/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_6_5 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 3085426712638649337626597142404389667960932422804813632692860066545593794159937803844856014457620776150742896826589183371430504367484813333213782152646301912010209060048547089211445070973490285640681239388004546807647690234527553559524671903584385 (-537822833380492209/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_6_6 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 3124149852017167199431171082372884845022158322212244268562859206940454914896143105158245586981789832303822275333441333088081533135394262998164612631680069986822970462926555048588457182658418886045439931984853980998152318582085509701801124229152897 (-2189502538513102581/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_6_7 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 958001057665871493049832623731909178292670825257277677722636040597073798430911497759877578568967956923124452213665817553115177538395014340364195841041627486849352338057124764393464345105169662418549552990953424059204181957830903099544109612687620 (-1102750795183416541737/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_6_8 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 958001057665871493049803705828972006153207343582267252588062866506766626751986409270438668433005280500324872200127810089918025848508497472329146399454588680352279423741884204523383086888396195596374344677360720280064558280285603758441816608624900 (-1102750813412781269607/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_6 : ChartTree 35 7 :=
  .split 2 true
    (.split 0 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p37_6_0)
      (.split 2 false
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_6_1)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_6_2))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_6_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_6_4))))
    (.split 0 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p37_6_5)
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p37_6_6)
        (.split 2 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_6_7)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_6_8))))

private theorem support_Hlawka330_advB3Span2Cap64p37_6 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_6.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_6_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_6_0.Valid model_Hlawka330_advB3Span2Cap64p37_6 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_6) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p37_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_6_1_valid : leaf_Hlawka330_advB3Span2Cap64p37_6_1.Valid model_Hlawka330_advB3Span2Cap64p37_6 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p37_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_6_2_valid : leaf_Hlawka330_advB3Span2Cap64p37_6_2.Valid model_Hlawka330_advB3Span2Cap64p37_6 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p37_6_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_6_3_valid : leaf_Hlawka330_advB3Span2Cap64p37_6_3.Valid model_Hlawka330_advB3Span2Cap64p37_6 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p37_6_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_6_4_valid : leaf_Hlawka330_advB3Span2Cap64p37_6_4.Valid model_Hlawka330_advB3Span2Cap64p37_6 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p37_6_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_6_5_valid : leaf_Hlawka330_advB3Span2Cap64p37_6_5.Valid model_Hlawka330_advB3Span2Cap64p37_6 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_6) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p37_6_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_6_6_valid : leaf_Hlawka330_advB3Span2Cap64p37_6_6.Valid model_Hlawka330_advB3Span2Cap64p37_6 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p37_6_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_6_7_valid : leaf_Hlawka330_advB3Span2Cap64p37_6_7.Valid model_Hlawka330_advB3Span2Cap64p37_6 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p37_6_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_6_8_valid : leaf_Hlawka330_advB3Span2Cap64p37_6_8.Valid model_Hlawka330_advB3Span2Cap64p37_6 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p37_6_8 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_6 : tree_Hlawka330_advB3Span2Cap64p37_6.Valid model_Hlawka330_advB3Span2Cap64p37_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p37_6_0_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p37_6_1_valid,leaf_Hlawka330_advB3Span2Cap64p37_6_2_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p37_6_3_valid,leaf_Hlawka330_advB3Span2Cap64p37_6_4_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p37_6_5_valid,⟨leaf_Hlawka330_advB3Span2Cap64p37_6_6_valid,⟨leaf_Hlawka330_advB3Span2Cap64p37_6_7_valid,leaf_Hlawka330_advB3Span2Cap64p37_6_8_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_6 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_6.orders model_Hlawka330_advB3Span2Cap64p37_6.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_6.orders model_Hlawka330_advB3Span2Cap64p37_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_6.orders model_Hlawka330_advB3Span2Cap64p37_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_6.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p37_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_6.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_6.signs i (model_Hlawka330_advB3Span2Cap64p37_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_6 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_6 valid_Hlawka330_advB3Span2Cap64p37_6
private def cap_Hlawka330_advB3Span2Cap64p37_7_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p37_7_5_valid : cap_Hlawka330_advB3Span2Cap64p37_7_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p37_7_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p37_7 : ChartReplay 64 29 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 4219855789654636861738991491545966137011254988206699124866815688270222335958448652579826834875109890584740043051645570609389183701842494084339811390574436993088010788471489095342105276278938663960152684393067690626360569527766283900483654516334257517550514028416516175485498184966956905157450230633177496115438420241107962578607032271775755982173840436764696372946428670370392245599593380195151881887442743301462367703435738974426152037531165609328495479228126294700046853870607162198233920039569148478146718814014645883576322134732968575703223721476681394606391626951465422290318934031872286659155016592926751627116889375976504842696770007407440812502490082691645646076961727447162741802144124221187224373703607184486675264833082701541390573188067033 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p37_6_3,cap_Hlawka330_advB3Span2Cap64p37_6_2,cap_Hlawka330_advB3Span2Cap64p37_6_6,cap_Hlawka330_advB3Span2Cap64p37_6_1,cap_Hlawka330_advB3Span2Cap64p37_6_4,cap_Hlawka330_advB3Span2Cap64p37_7_5,cap_Hlawka330_advB3Span2Cap64p37_6_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_7_0 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 2467257677255862751809740386759388339822872444265840178421671556405624930027579714353805579782040715657909905721819875944987669700995699447041179530571936972333865035747080017679557317423729583653222686083959427373174955348201240704234315575464192 (-549768861376557457731/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_7_1 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 2297194735733704276410674481613751896236921094590981729145332060261027430527276736143276862912561075386811639433892303476870553439544962251223075532997580981125110345335173949247624086209696833896775046629668580157197490068944859754160735676924033 (-140918270155619261583/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_7_2 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 2901863334019870161470799033721804406062582553784625691257929151315958226138230443487764495399214357004220211837025011462772306274570987247537054143409074378426496500698885289391183068439171258345761991615028089831762233599599427410920106663850113 (-1078913462722840472847/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_7_3 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 1386217688678993414987214151820525567703957026182209872871221118600041499049529142397304574902314540438415115405330945298241693782585948780751430191209945821901805505169483267366004740945558811265558833006416151278533830424766076383102759580016897 (-1120018468787987623977/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_7_4 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 2928594987130383246671406340556096277097003158920767998901505308726836576025270850664577888377723396669973233996403777307594252412696617519797398571406849940592635748889808824461042562681253167483091336680905762576230771529384206019471453785723009 (-2181729882188225289/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_7_5 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 2031523719518404260205095328362809168887438441097042705992596547645275217409572608407191863023420542479567513180595454891722658362517124113376964869680515317426967217020164412757703684953024280940399381756862042347709256883187768117592136031195396 (-113016910068426205767/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_7_6 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 1884141586291853049196646629799289257038316306016629848760440707358853698596638766726545569851470464614428663296006972677715452699294407672455815716381162753907532512598697568916372212985446687477086278931533452439101233950310728128345935305683074 (-282838537523968375857/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_7 : ChartTree 29 7 :=
  .split 2 true
    (.split 0 true
      (.split 2 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_7_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_7_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_7_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_7_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p37_7_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p37_7_5)))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p37_7_6)

private theorem support_Hlawka330_advB3Span2Cap64p37_7 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_7.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_7_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_7_0.Valid model_Hlawka330_advB3Span2Cap64p37_7 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p37_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_7_1_valid : leaf_Hlawka330_advB3Span2Cap64p37_7_1.Valid model_Hlawka330_advB3Span2Cap64p37_7 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p37_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_7_2_valid : leaf_Hlawka330_advB3Span2Cap64p37_7_2.Valid model_Hlawka330_advB3Span2Cap64p37_7 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p37_7_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_7_3_valid : leaf_Hlawka330_advB3Span2Cap64p37_7_3.Valid model_Hlawka330_advB3Span2Cap64p37_7 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p37_7_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_7_4_valid : leaf_Hlawka330_advB3Span2Cap64p37_7_4.Valid model_Hlawka330_advB3Span2Cap64p37_7 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p37_7_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_7_5_valid : leaf_Hlawka330_advB3Span2Cap64p37_7_5.Valid model_Hlawka330_advB3Span2Cap64p37_7 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p37_7_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_7_6_valid : leaf_Hlawka330_advB3Span2Cap64p37_7_6.Valid model_Hlawka330_advB3Span2Cap64p37_7 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_7) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p37_7_6 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_7 : tree_Hlawka330_advB3Span2Cap64p37_7.Valid model_Hlawka330_advB3Span2Cap64p37_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p37_7_0_valid,leaf_Hlawka330_advB3Span2Cap64p37_7_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p37_7_2_valid,leaf_Hlawka330_advB3Span2Cap64p37_7_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p37_7_4_valid,leaf_Hlawka330_advB3Span2Cap64p37_7_5_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p37_7_6_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_7 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_7.orders model_Hlawka330_advB3Span2Cap64p37_7.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_7.orders model_Hlawka330_advB3Span2Cap64p37_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_7.orders model_Hlawka330_advB3Span2Cap64p37_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_7.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_7_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p37_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_7.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_7.signs i (model_Hlawka330_advB3Span2Cap64p37_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_7 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_7 valid_Hlawka330_advB3Span2Cap64p37_7
private def cap_Hlawka330_advB3Span2Cap64p37_8_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p37_8_1_valid : cap_Hlawka330_advB3Span2Cap64p37_8_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p37_8_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p37_8 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 4868426779618684164581501690747039675267910866787476611357384164570104091651833953369070644244188979492887875532364196353370501119036107031658549320592081711610031661924793122909704543392732843037196954717952308626736199408683408107643371238742561626201902734278531823339868823696046941541170468104206077574725773464569057009736090175801750539034527040656243791170343853812642527694570024527588550485462830011838040524057008449560133626271315525498868893348243295149 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p37_6_0,cap_Hlawka330_advB3Span2Cap64p37_8_1,cap_Hlawka330_advB3Span2Cap64p37_6_2,cap_Hlawka330_advB3Span2Cap64p37_6_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_8_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 2340402245052991456512590669550400234462554903910888637702945761245699472932447801498702230746053870147663676392493360371224696751174914672054198987024227994508353007325253218677996583442386332110472150189038435929807039528089015616745467715002880 (-112945723369341372909/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_8_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3292088015112129573175057658661713544584254242112419195774600265710398996746818947463346919530375007819001387484852935972040607561516020786256152886996058651440777095449083540121173429842342091212323991743042933989183235721044419474969736199225473 (-223371608505033495549/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_8_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 2419201740035930952890313572024447361408692781987615803238010126984801114940247606249046214995007620054249363860405418685543206147499839772471333525780327090699588671092146352712038518189146138858296092262757218002171879091246598335620354408349953 (-1109060291877521724609/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_8_3 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 2392795595426854173997071697343774457205400858782089014278045821232589480746824958739847024962572754867703750092107906562146046039477340753277659475695645845244169838785876184466180820651975247311090699775042787526101780564498304823476850945909251 (-1124222870306767484673/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_8 : ChartTree 18 4 :=
  .split 1 false
    (.leaf leaf_Hlawka330_advB3Span2Cap64p37_8_0)
    (.split 0 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p37_8_1)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p37_8_2)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p37_8_3)))

private theorem support_Hlawka330_advB3Span2Cap64p37_8 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_8.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_8_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_8_0.Valid model_Hlawka330_advB3Span2Cap64p37_8 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_8) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p37_8_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_8_1_valid : leaf_Hlawka330_advB3Span2Cap64p37_8_1.Valid model_Hlawka330_advB3Span2Cap64p37_8 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_8) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p37_8_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_8_2_valid : leaf_Hlawka330_advB3Span2Cap64p37_8_2.Valid model_Hlawka330_advB3Span2Cap64p37_8 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p37_8_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_8_3_valid : leaf_Hlawka330_advB3Span2Cap64p37_8_3.Valid model_Hlawka330_advB3Span2Cap64p37_8 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p37_8_3 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_8 : tree_Hlawka330_advB3Span2Cap64p37_8.Valid model_Hlawka330_advB3Span2Cap64p37_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB3Span2Cap64p37_8_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p37_8_1_valid,⟨leaf_Hlawka330_advB3Span2Cap64p37_8_2_valid,leaf_Hlawka330_advB3Span2Cap64p37_8_3_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_8 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_8.orders model_Hlawka330_advB3Span2Cap64p37_8.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_8.orders model_Hlawka330_advB3Span2Cap64p37_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_8.orders model_Hlawka330_advB3Span2Cap64p37_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_8.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_8_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p37_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_8.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_8.signs i (model_Hlawka330_advB3Span2Cap64p37_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_8 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_8 valid_Hlawka330_advB3Span2Cap64p37_8
private def model_Hlawka330_advB3Span2Cap64p37_9 : ChartReplay 64 46 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 218728925901066716915373786310395863226890936434480434641857002242600641352970685870090194752257191377634979076874542869776718717264212271582359982974173438937300634588316973507889772512895687093295125468119701627608366738123824263577725069128711352118369236199892251242737450675507624099744070665713190321033203260616706649348201897162033562427111576329964195232373659267485077830703303026567063540908291048260495235031885074779599124415371984168975466382103872084597316447561035838640142924539597368397774284832149897595036151872790707669082111548709068772232213669735463096223465075122200709963460494254130482766816237884425339434326965410350874229506361295343604632151935277393422825566013021617407416212222248133793956140349410848780822689288927207447660524343995530602618172003815234746080316005655725750391606449246948505102153702195683972623335309185949588280149077214747960526339464429773319573984085815774389469071141226694739481037998170264253371195310246988900837407669427846553198441016912809041172621661511129697964497616124020199567818337700058063208048268979113453534835562903381649498521995076428650630650544420817386479994036007085765309581656391742939588616481300387360912 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p37_6_0,cap_Hlawka330_advB3Span2Cap64p37_6_2,cap_Hlawka330_advB3Span2Cap64p37_6_4,cap_Hlawka330_advB3Span2Cap64p37_6_3,cap_Hlawka330_advB3Span2Cap64p37_6_6,cap_Hlawka330_advB3Span2Cap64p37_8_1,cap_Hlawka330_advB3Span2Cap64p37_6_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_9_0 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2051585092113007735549376174950678293833462328746206735269270942924686004504514123204353923642556604415943866511407415958746443050611000364199857718446028579158669290820641553712436755708758014744431740875413926060600505858394240008673795463737477 (-1130560180950728145399/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_9_1 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2504110881383791776008227563302354546329655636010456347350995543172014798213477774362312854639606569042954605655505534797156376079157884301741526669873440562032247917340465205425746423220463331173462379967902897070452310770795472248158041608929415 (-1116878203213423129641/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_9_2 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2750960072421856422150831367160490746824331627669264838407608130466429218412128512187955146697261455270328798883405055222581397725828495944524515680705592530956961293504819195866168708551453296041724693041724019894346019457179740769683413058191489 (-559110694941414259197/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_9_3 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2819998271495276517576818792172824685898344589189652716544464479040673978234321334281839165043175004254713598533545178219737641789237730823770189418147334561775879301354374398316588710915988063981114748808679005393368902205819455106954274353938689 (-139644374310881307327/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_9_4 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 1407485581181977583193266340877529197160363066129835935772823941900350047597872181862642860259473373631898952530556169586946133070832654457075170956010538026265181092966122718457135427017571754735264202143068100587851069667615292297320670901670146 (-224202510796844366043/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_9_5 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 1133251193478183370534789618930596068432610002656021869069322711596447132072648137925683674332256556488193015148957590248428956702010845558540224278946914482693010215013928334330426153111651335980137598448027946288712620098652631161647747450307074 (-140899985030240208687/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_9_6 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2038685297253973926910944086755674124301773728743772082638523040482109584716914493865346103143884354309227655570781145993227475934603091633839266181212318294639667233163760699792710267883619526338029482030041765365556026240532616458927698595065989 (-1125524841026242254699/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_9_7 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2339790037977872195679809797717728292935454278191276888717575567731055795573748681638987694454626964023034442052923624065678804199601341665947594587310352061292891496884880797576230536399685583816417521957795398906924765354575474692437335713218689 (-138800438964301371537/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_9_8 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 1686473429674611530332862321121462201046211486036308615284195631102343689179662957197547206475540691810992914342391738351474056238137123835403153381747802843154726193042183279268701934127608912826423093464969083639120991210698267001687053381423618 (-1131699124556963563941/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_9_9 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2520521021184697395252734808950624652506956747818333737897776363416745722152292571083687092697659219013538263136618631139943713082792202056859074677126657816324550330044143963142755880372481990933717875174844813326856921652226008306798594460835969 (-1092946104477191204781/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_9_10 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 1264307474773769023618969357874056091909100705838691186314427488958075884665230974232951146655832798289933963595919705829104914258013320589940658592441162489152655438822087363407626425126181017345967578287576461831944470567466520492156900884267265 (-112855101471132758463/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_9_11 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 794945339763934909889086783508142406432779342323168000063530012938031940680158458869069904164113442437297648109200331084521130123066179228608273938738346679821039218862846516108299176441913666370971737555174843086262451886780949189577577029853446 (-225118033831308859143/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_9 : ChartTree 46 7 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p37_9_0)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p37_9_1)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p37_9_2)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p37_9_3)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p37_9_4)))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_9_5))))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p37_9_6)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p37_9_7)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_9_8)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p37_9_9)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p37_9_10))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p37_9_11)))))

private theorem support_Hlawka330_advB3Span2Cap64p37_9 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_9.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_9_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_9_0.Valid model_Hlawka330_advB3Span2Cap64p37_9 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_9) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p37_9_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_9_1_valid : leaf_Hlawka330_advB3Span2Cap64p37_9_1.Valid model_Hlawka330_advB3Span2Cap64p37_9 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p37_9_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_9_2_valid : leaf_Hlawka330_advB3Span2Cap64p37_9_2.Valid model_Hlawka330_advB3Span2Cap64p37_9 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p37_9_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_9_3_valid : leaf_Hlawka330_advB3Span2Cap64p37_9_3.Valid model_Hlawka330_advB3Span2Cap64p37_9 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p37_9_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_9_4_valid : leaf_Hlawka330_advB3Span2Cap64p37_9_4.Valid model_Hlawka330_advB3Span2Cap64p37_9 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p37_9_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_9_5_valid : leaf_Hlawka330_advB3Span2Cap64p37_9_5.Valid model_Hlawka330_advB3Span2Cap64p37_9 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p37_9_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_9_6_valid : leaf_Hlawka330_advB3Span2Cap64p37_9_6.Valid model_Hlawka330_advB3Span2Cap64p37_9 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_9) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p37_9_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_9_7_valid : leaf_Hlawka330_advB3Span2Cap64p37_9_7.Valid model_Hlawka330_advB3Span2Cap64p37_9 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p37_9_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_9_8_valid : leaf_Hlawka330_advB3Span2Cap64p37_9_8.Valid model_Hlawka330_advB3Span2Cap64p37_9 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p37_9_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_9_9_valid : leaf_Hlawka330_advB3Span2Cap64p37_9_9.Valid model_Hlawka330_advB3Span2Cap64p37_9 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p37_9_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_9_10_valid : leaf_Hlawka330_advB3Span2Cap64p37_9_10.Valid model_Hlawka330_advB3Span2Cap64p37_9 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p37_9_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_9_11_valid : leaf_Hlawka330_advB3Span2Cap64p37_9_11.Valid model_Hlawka330_advB3Span2Cap64p37_9 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p37_9_11 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_9 : tree_Hlawka330_advB3Span2Cap64p37_9.Valid model_Hlawka330_advB3Span2Cap64p37_9 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p37_9_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p37_9_1_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p37_9_2_valid,⟨leaf_Hlawka330_advB3Span2Cap64p37_9_3_valid,leaf_Hlawka330_advB3Span2Cap64p37_9_4_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p37_9_5_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p37_9_6_valid,⟨leaf_Hlawka330_advB3Span2Cap64p37_9_7_valid,⟨leaf_Hlawka330_advB3Span2Cap64p37_9_8_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p37_9_9_valid,leaf_Hlawka330_advB3Span2Cap64p37_9_10_valid⟩,leaf_Hlawka330_advB3Span2Cap64p37_9_11_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_9 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_9.orders model_Hlawka330_advB3Span2Cap64p37_9.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_9.orders model_Hlawka330_advB3Span2Cap64p37_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_9.orders model_Hlawka330_advB3Span2Cap64p37_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_9.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_8_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p37_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_9.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_9.signs i (model_Hlawka330_advB3Span2Cap64p37_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_9 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_9 valid_Hlawka330_advB3Span2Cap64p37_9

private def model_Hlawka330_advB3Span2Cap64p37_10 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_10_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2808157284396776134014745731781907123091379023948052993849811931522623842959936189417830265095201046768315059190819213093589265401143822660563265017043963844263400268836359548711776760518160473744677474491121186087174033487896162352169484563173377 (-559340174457994364209/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_10 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p37_10_0

private theorem support_Hlawka330_advB3Span2Cap64p37_10 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_10.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_10_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_10_0.Valid model_Hlawka330_advB3Span2Cap64p37_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_10) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p37_10_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_10 : tree_Hlawka330_advB3Span2Cap64p37_10.Valid model_Hlawka330_advB3Span2Cap64p37_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p37_10_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_10 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_10.orders model_Hlawka330_advB3Span2Cap64p37_10.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_10.orders model_Hlawka330_advB3Span2Cap64p37_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_10.orders model_Hlawka330_advB3Span2Cap64p37_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_10.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p37_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_10.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_10.signs i (model_Hlawka330_advB3Span2Cap64p37_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_10 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_10 valid_Hlawka330_advB3Span2Cap64p37_10

private def model_Hlawka330_advB3Span2Cap64p37_11 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_11_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2808157284396776134014745731781907123091379023948052993849811931522623842959936189417830265095201046768315059190819213093589265401143822660563265017043963844263400268836359548711776760518160473744677474491121186087174033487896162352169484563173377 (-1118680347746692435883/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_11 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p37_11_0

private theorem support_Hlawka330_advB3Span2Cap64p37_11 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_11.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_11_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_11_0.Valid model_Hlawka330_advB3Span2Cap64p37_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_11) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p37_11_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_11 : tree_Hlawka330_advB3Span2Cap64p37_11.Valid model_Hlawka330_advB3Span2Cap64p37_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p37_11_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_11 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_11.orders model_Hlawka330_advB3Span2Cap64p37_11.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_11.orders model_Hlawka330_advB3Span2Cap64p37_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_11.orders model_Hlawka330_advB3Span2Cap64p37_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_11.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p37_11.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_11.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_11.signs i (model_Hlawka330_advB3Span2Cap64p37_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_11 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_11 valid_Hlawka330_advB3Span2Cap64p37_11

private def model_Hlawka330_advB3Span2Cap64p37_12 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_12_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2213400064438733172430956455765155425682281221752665852424476247028070330807855228991818777404772950782890719423063980617859617094924945941280565539596254735108679109842661930215475100015643616562189030048794635092910587520860002466610303120543745 (-559340169457994364209/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_12 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p37_12_0

private theorem support_Hlawka330_advB3Span2Cap64p37_12 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_12.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_12_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_12_0.Valid model_Hlawka330_advB3Span2Cap64p37_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_12) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p37_12_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_12 : tree_Hlawka330_advB3Span2Cap64p37_12.Valid model_Hlawka330_advB3Span2Cap64p37_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p37_12_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_12 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_12.orders model_Hlawka330_advB3Span2Cap64p37_12.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_12.orders model_Hlawka330_advB3Span2Cap64p37_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_12.orders model_Hlawka330_advB3Span2Cap64p37_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_12.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p37_12.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_12.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_12.signs i (model_Hlawka330_advB3Span2Cap64p37_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_12 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_12 valid_Hlawka330_advB3Span2Cap64p37_12

private def model_Hlawka330_advB3Span2Cap64p37_13 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_13_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 997624106913753233275777104491476656097800101241988394993662126734101978208259720316901608621578284813009125169912336209362026767891871048907869433850723885700727001148667661813975408646263514937926731465788111823600682154260000769 (-559340158571184060357/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_13 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p37_13_0

private theorem support_Hlawka330_advB3Span2Cap64p37_13 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_13.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_13_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_13_0.Valid model_Hlawka330_advB3Span2Cap64p37_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_13) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p37_13_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_13 : tree_Hlawka330_advB3Span2Cap64p37_13.Valid model_Hlawka330_advB3Span2Cap64p37_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p37_13_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_13 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_13.orders model_Hlawka330_advB3Span2Cap64p37_13.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_13.orders model_Hlawka330_advB3Span2Cap64p37_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_13.orders model_Hlawka330_advB3Span2Cap64p37_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_13.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p37_13.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_13.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_13.signs i (model_Hlawka330_advB3Span2Cap64p37_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_13 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_13 valid_Hlawka330_advB3Span2Cap64p37_13
private def model_Hlawka330_advB3Span2Cap64p37_14 : ChartReplay 64 20 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 30385457916986861786202260448008296255677170477003455254958216231874440206659046359533681056030795158492495194313353633652708295509566088518748003128528769708425775460548116215572494566637905104572828948803787110760528260054029921679873266527137695064076291466981257871550384706457205130158287893346943953342543066019051273120121651983032682130481751450419828954001266349392540148298769956282295769655271830475779841016926136985288059463279031094431452524975235298793767779470598702611108614055769207053420953431325359 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p37_6_0,cap_Hlawka330_advB3Span2Cap64p37_6_1,cap_Hlawka330_advB3Span2Cap64p37_6_2,cap_Hlawka330_advB3Span2Cap64p37_6_4,cap_Hlawka330_advB3Span2Cap64p37_6_3,cap_Hlawka330_advB3Span2Cap64p37_6_5,cap_Hlawka330_advB3Span2Cap64p37_6_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_14_0 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 2772782972938652811220392645066867424219214065153315963971042894231658618978164807423567417826175150179326159516009522527385429538906528771277522502310917653621755112978040382251347203323726595201598292785959989426533520428134748377201638187540609 (-70573050543239732733/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_14_1 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 2935185642177069584813400647609974138713274714510117151391611020388013582827491879250516116523995385408193681908258538299093237073420600320289566058084997092763442891520431595940643384453056005558913292063613987324672490866197668377487393018753153 (-451525517913135193479/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_14_2 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 1885210786778006730732695292519431494763977021432002691013376776141274992139386786836244598414647577893827120590161521574265913266659617681393791343583831071620584214194166095398855283237912062330097100145822271446012487610750257102090241544237185 (-565141042178874681297/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_14_3 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 2347794338131260852142673580414654692256353811559987322754003588440940305042721151757080168858503791906617491573661378236811870900890065636080149231549252314473907016404951020749994342765733852261768824727188611872325312328748793816747004869763331 (-112174523796564314823/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_14_4 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3775887677668787143627427360278664795535235767489943641994564666387827851838237395758818281256844987326708437811148916984500994570870663902780768089395322292810762594854829216429231630969900869651785982490211997747789372836503170732633800054820993 (-543617934117164057781/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_14_5 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3467871878595317319388736271738175287519641679873419269629450426806031859693447349196519293236279142002980182004427485444673223879192825584017409895961492450032770987904588895059438846940869583917302064090931887559677125814687624154889920259674241 (-1101362956975269761367/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_14_6 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 1426122785709603719165043850961455179027037133648854202595292199570055595566270373799764951682293678387829321476620577047168196761687997703971014097527574376126220338761326867916690711120690747313356816092970025962882529777589098056363171004649731 (-110673861774192068109/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_14_7 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 1426122759662672340728113092837034121518271224952375130636249637533911412910210812083665848619226261997531745624509584778692096254010364036537637071173487394118689655997919574381322667556482281758973985954281209676721717557553779499637765946839299 (-1106738603765013222249/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_14 : ChartTree 20 7 :=
  .split 2 true
    (.split 0 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p37_14_0)
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p37_14_1)
        (.split 2 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_14_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_14_3))))
    (.split 0 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p37_14_4)
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p37_14_5)
        (.split 2 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_14_6)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_14_7))))

private theorem support_Hlawka330_advB3Span2Cap64p37_14 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_14.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_14_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_14_0.Valid model_Hlawka330_advB3Span2Cap64p37_14 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_14) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p37_14_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_14_1_valid : leaf_Hlawka330_advB3Span2Cap64p37_14_1.Valid model_Hlawka330_advB3Span2Cap64p37_14 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_14) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p37_14_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_14_2_valid : leaf_Hlawka330_advB3Span2Cap64p37_14_2.Valid model_Hlawka330_advB3Span2Cap64p37_14 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_14) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p37_14_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_14_3_valid : leaf_Hlawka330_advB3Span2Cap64p37_14_3.Valid model_Hlawka330_advB3Span2Cap64p37_14 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_14) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p37_14_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_14_4_valid : leaf_Hlawka330_advB3Span2Cap64p37_14_4.Valid model_Hlawka330_advB3Span2Cap64p37_14 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_14) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p37_14_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_14_5_valid : leaf_Hlawka330_advB3Span2Cap64p37_14_5.Valid model_Hlawka330_advB3Span2Cap64p37_14 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_14) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p37_14_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_14_6_valid : leaf_Hlawka330_advB3Span2Cap64p37_14_6.Valid model_Hlawka330_advB3Span2Cap64p37_14 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_14) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p37_14_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_14_7_valid : leaf_Hlawka330_advB3Span2Cap64p37_14_7.Valid model_Hlawka330_advB3Span2Cap64p37_14 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_14) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p37_14_7 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_14 : tree_Hlawka330_advB3Span2Cap64p37_14.Valid model_Hlawka330_advB3Span2Cap64p37_14 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p37_14_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p37_14_1_valid,⟨leaf_Hlawka330_advB3Span2Cap64p37_14_2_valid,leaf_Hlawka330_advB3Span2Cap64p37_14_3_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p37_14_4_valid,⟨leaf_Hlawka330_advB3Span2Cap64p37_14_5_valid,⟨leaf_Hlawka330_advB3Span2Cap64p37_14_6_valid,leaf_Hlawka330_advB3Span2Cap64p37_14_7_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_14 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_14.orders model_Hlawka330_advB3Span2Cap64p37_14.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_14.orders model_Hlawka330_advB3Span2Cap64p37_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_14.orders model_Hlawka330_advB3Span2Cap64p37_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_14.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p37_14.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_14.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_14.signs i (model_Hlawka330_advB3Span2Cap64p37_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_14 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_14 valid_Hlawka330_advB3Span2Cap64p37_14
private def model_Hlawka330_advB3Span2Cap64p37_15 : ChartReplay 64 19 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 229060380233898592481551010406791657783453934529997543552336428033181492738542781434598218126661258892520695321560272957580640917701846455791342471524975052439268758307373093528875890514886147409187547652812171226146552002940732403092951215180169659879315028799219406781554944870744303121508399440277814073807965337870462006826660927864478049437817160797093006165531772691621390184066057722926006978296114044651953682281914697367773459134739320625625787990041813601855643730720020108505219441 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p37_6_0,cap_Hlawka330_advB3Span2Cap64p37_8_1,cap_Hlawka330_advB3Span2Cap64p37_7_5,cap_Hlawka330_advB3Span2Cap64p37_6_2,cap_Hlawka330_advB3Span2Cap64p37_6_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_15_0 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 2867541032073189899018108117578542142903596811984574367381288714892082871850604138258400307521033506701151942379263044286780117219018038545081295764588694840505402508044806409652620940715826971738728789309054199913179670990130082544614279303635073 (-1123600338049203862899/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_15_1 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 2053810359601461695675708107349083759037197510724875287204732637495610569954955828560323522343664182040478383856450592526768782427776783607384305742428517195817732385058738169152598698317330186290421186676302152226701365398489384731814738476368129 (-1125928589795010486771/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_15_2 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 2767481979605306866174847420104006502509058230583212195619722999813662461328000563714206649142416550801190681205436820857521046186597631628721112181532878958137963676989543554904738266018900122873047745225851147421079333410984208199725466598830211 (-1106478246395598340539/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_15_3 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 1983845254428009334167449679532515189166060811947004783675553528313162931941703504785438017237640829735078997951079889601440935279804041725038733819756410122062984428082099238533213193708069930531095708598252046567354373489332423254174181597839620 (-70607427522434800947/15625000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_15 : ChartTree 19 5 :=
  .split 0 false
    (.leaf leaf_Hlawka330_advB3Span2Cap64p37_15_0)
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p37_15_1)
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p37_15_2)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p37_15_3)))

private theorem support_Hlawka330_advB3Span2Cap64p37_15 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_15.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_15_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_15_0.Valid model_Hlawka330_advB3Span2Cap64p37_15 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_15) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p37_15_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_15_1_valid : leaf_Hlawka330_advB3Span2Cap64p37_15_1.Valid model_Hlawka330_advB3Span2Cap64p37_15 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_15) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p37_15_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_15_2_valid : leaf_Hlawka330_advB3Span2Cap64p37_15_2.Valid model_Hlawka330_advB3Span2Cap64p37_15 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_15) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p37_15_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_15_3_valid : leaf_Hlawka330_advB3Span2Cap64p37_15_3.Valid model_Hlawka330_advB3Span2Cap64p37_15 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_15) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p37_15_3 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_15 : tree_Hlawka330_advB3Span2Cap64p37_15.Valid model_Hlawka330_advB3Span2Cap64p37_15 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB3Span2Cap64p37_15_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p37_15_1_valid,⟨leaf_Hlawka330_advB3Span2Cap64p37_15_2_valid,leaf_Hlawka330_advB3Span2Cap64p37_15_3_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_15 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_15.orders model_Hlawka330_advB3Span2Cap64p37_15.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_15.orders model_Hlawka330_advB3Span2Cap64p37_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_15.orders model_Hlawka330_advB3Span2Cap64p37_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_15.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_8_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_7_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p37_15.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_15.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_15.signs i (model_Hlawka330_advB3Span2Cap64p37_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_15 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_15 valid_Hlawka330_advB3Span2Cap64p37_15
private def model_Hlawka330_advB3Span2Cap64p37_16 : ChartReplay 64 39 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 15803606724004673236912745960304411656079229383261817805471906737092848346497596907384861892038106037369061131706373079799446127025685039342042367092904453780136611548784617364770818762007397942211063574659239058406686302678169916108110430714973609509820640091997698295915657456346143308420805532991453533105149077761796543652412664078901512270124864860138167007221305352326321899340113908037269799024169452575793708149010098414250561535532171664963005071474226722908445859436859504217818861433142471638691588767063303689543487588171234797596347581353912508330811667984649858571348069708732197226428107668371889544977231174872022772246640586553947209759124259677549935213823748317775879512370810652844495901349697249856284464911194511819221690298064715048321288074190494097615196399020796488939351076323561754908204168359492397858424190436122207063576442990412198416030911209488392209417845755915641409165714953999641217993448153218683498532597771203014629504335990975630373530665504138263670747113451620257165 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p37_6_1,cap_Hlawka330_advB3Span2Cap64p37_6_0,cap_Hlawka330_advB3Span2Cap64p37_6_3,cap_Hlawka330_advB3Span2Cap64p37_8_1,cap_Hlawka330_advB3Span2Cap64p37_6_2,cap_Hlawka330_advB3Span2Cap64p37_6_6,cap_Hlawka330_advB3Span2Cap64p37_6_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p37_16_0 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 2042322933549492311953458712705225097519139567724849133951813227125271448296698900883371235151013437743442472692778737330800632425597132527043716276091580952155118558652850840841186860050830207289457210770214956967675283949991210856939138949357824 (-2231986491408602526813/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_16_1 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 2417144423161005249735760937500820989252475265920586645941770091036638913612751962320706750069899887893045348176064865069050296128420541707936203953847811038877611136600497453639346142866036009630519276595652303060337202737060344392963693432356993 (-2203779194981334314967/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_16_2 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 1777603073127338872722945015397018043326855366296438991790797874273488902911899536829254122858976269103368310299562486153820199133586617346948240334351203358046856034801515694966797501070302055168261449996772772319729284607221904189291209092501764 (-112151948383362225111/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_16_3 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 1624017055738140253985761008585177401872269220310164481683606701181008794025359210468745998728438729803961688706898205472015145268565096726391937933329545912137134174069607711468203968708485368024873450443973569132038161171765546056900371703406722 (-2211203264345319522333/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_16_4 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 2307844023627778281564639106107145219317896159719913877941046616665706174584913687930286619644154775415698825466965206798093713780923921750927396666819357731911536983681071772524654492847209524165835300392538716330219755820256195982144104414662918 (-27878478226832821341/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_16_5 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 1893337715884324439695394131572771827182799434022080121457330043384464588929371212029940074395756109797048469957222286675663778135948476045485354823746525902016369514650317502398491888343938434816974667627822042489706032651765358470598860087959814 (-70641010129231316877/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_16_6 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 2125099638672331435018106984121233371276894675496758275590273255066669527207193652280717638719393868001874530121694802738815197413916449892308061936970649195630381407420825744814101894276380503078987687768989970009601261948467083721183264453275778 (-439463530377579092601/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_16_7 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 1838919685440552581076459632178762466084192598313789999503019645186298652993472970929953964771594747656342498695328368940410200172253037630597424665699642306518498487401555175912123223479501460412284371158170753188807481925070080175142235418480770 (-223566867880479457179/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p37_16_8 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 2420769895539570398810107851849714997279410821349743684211606243558167837714128147933320516688630425501233545518374403869589259194267686929623175966154510607164224710464329573884861666555067984184968911142392515232990113898432662228275136705798274 (-43601550192665900589/10000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p37_16 : ChartTree 39 7 :=
  .split 2 false
    (.split 0 true
      (.split 2 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p37_16_0)
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p37_16_1)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p37_16_2)))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p37_16_3))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p37_16_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p37_16_5)))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p37_16_6)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p37_16_7))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p37_16_8))

private theorem support_Hlawka330_advB3Span2Cap64p37_16 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p37_16.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p37_16_0_valid : leaf_Hlawka330_advB3Span2Cap64p37_16_0.Valid model_Hlawka330_advB3Span2Cap64p37_16 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_16) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p37_16_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_16_1_valid : leaf_Hlawka330_advB3Span2Cap64p37_16_1.Valid model_Hlawka330_advB3Span2Cap64p37_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p37_16_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_16_2_valid : leaf_Hlawka330_advB3Span2Cap64p37_16_2.Valid model_Hlawka330_advB3Span2Cap64p37_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p37_16_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_16_3_valid : leaf_Hlawka330_advB3Span2Cap64p37_16_3.Valid model_Hlawka330_advB3Span2Cap64p37_16 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_16) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p37_16_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_16_4_valid : leaf_Hlawka330_advB3Span2Cap64p37_16_4.Valid model_Hlawka330_advB3Span2Cap64p37_16 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_16) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p37_16_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_16_5_valid : leaf_Hlawka330_advB3Span2Cap64p37_16_5.Valid model_Hlawka330_advB3Span2Cap64p37_16 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_16) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p37_16_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_16_6_valid : leaf_Hlawka330_advB3Span2Cap64p37_16_6.Valid model_Hlawka330_advB3Span2Cap64p37_16 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_16) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p37_16_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_16_7_valid : leaf_Hlawka330_advB3Span2Cap64p37_16_7.Valid model_Hlawka330_advB3Span2Cap64p37_16 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_16) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p37_16_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p37_16_8_valid : leaf_Hlawka330_advB3Span2Cap64p37_16_8.Valid model_Hlawka330_advB3Span2Cap64p37_16 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p37_16) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p37_16_8 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p37_16 : tree_Hlawka330_advB3Span2Cap64p37_16.Valid model_Hlawka330_advB3Span2Cap64p37_16 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p37_16_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p37_16_1_valid,leaf_Hlawka330_advB3Span2Cap64p37_16_2_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p37_16_3_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p37_16_4_valid,leaf_Hlawka330_advB3Span2Cap64p37_16_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p37_16_6_valid,leaf_Hlawka330_advB3Span2Cap64p37_16_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p37_16_8_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_16 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p37_16.orders model_Hlawka330_advB3Span2Cap64p37_16.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p37_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p37_16.orders model_Hlawka330_advB3Span2Cap64p37_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p37_16.orders model_Hlawka330_advB3Span2Cap64p37_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p37_16.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_8_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p37_6_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p37_16.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p37_16.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p37_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p37_16.signs i (model_Hlawka330_advB3Span2Cap64p37_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p37_16 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p37_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p37_16 valid_Hlawka330_advB3Span2Cap64p37_16
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 17) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 17 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 17 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,true],![true,true,false]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![true,false,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![true,false,false]],![![true,true,true],![false,true,true],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![true,true,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_10 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_11 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_12 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_13 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_14 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_15 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p37_16 p ha hb X h

#print axioms solution
