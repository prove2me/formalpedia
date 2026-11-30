-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p29
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:41:21.697135+00:00
-- url     : https://prove2.me/submissions/5362166d-e624-4c26-9d9b-a18422258fef

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B2Span2N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110187888589, 10110187888592), (10220724972794, 10220724972797), (10331609660340, 10331609660343),
  (10442840378331, 10442840378334), (10554415572870, 10554415572873), (10666333708688, 10666333708691), (10778593268780, 10778593268783),
  (10891192754058, 10891192754061), (11004130683008, 11004130683011), (11117405591354, 11117405591357), (11231016031737, 11231016031740),
  (11344960573399, 11344960573402), (11459237801874, 11459237801877), (11573846318686, 11573846318689), (11688784741062, 11688784741065),
  (11804051701643, 11804051701646), (11919645848206, 11919645848209), (12035565843397, 12035565843400), (12151810364461, 12151810364464),
  (12268378102989, 12268378102992), (12385267764664, 12385267764667), (12502478069015, 12502478069018), (12620007749182, 12620007749185),
  (12737855551673, 12737855551676), (12856020236147, 12856020236150), (12974500575182, 12974500575185), (13093295354061, 13093295354064),
  (13212403370558, 13212403370561), (13331823434733, 13331823434736), (13451554368726, 13451554368729), (13571595006558, 13571595006561),
  (13691944193940, 13691944193943), (13812600788082, 13812600788085), (13933563657507, 13933563657510), (14054831681870, 14054831681873),
  (14176403751782, 14176403751785), (14298278768635, 14298278768638), (14420455644434, 14420455644437), (14542933301628, 14542933301631),
  (14665710672953, 14665710672956), (14788786701269, 14788786701272), (14912160339403, 14912160339406), (15035830550003, 15035830550006),
  (15159796305384, 15159796305387), (15284056587383, 15284056587386), (15408610387218, 15408610387221), (15533456705346, 15533456705349),
  (15658594551326, 15658594551329), (15784022943687, 15784022943690), (15909740909795, 15909740909798), (16035747485724, 16035747485727),
  (16162041716129, 16162041716132), (16288622654126, 16288622654129), (16415489361166, 16415489361169), (16542640906917, 16542640906920),
  (16670076369152, 16670076369155), (16797794833630, 16797794833633), (16925795393985, 16925795393988), (17054077151616, 17054077151619),
  (17182639215581, 17182639215584), (17311480702490, 17311480702493), (17440600736401, 17440600736404), (17569998448718, 17569998448721),
  (17699672978095, 17699672978098), (17829623470331, 17829623470334), (17959849078279, 17959849078282), (18090348961753, 18090348961756),
  (18221122287430, 18221122287433), (18352168228764, 18352168228767), (18483485965893, 18483485965896), (18615074685555, 18615074685558),
  (18746933580999, 18746933581002), (18879061851903, 18879061851906), (19011458704288, 19011458704291), (19144123350439, 19144123350442),
  (19277055008825, 19277055008828), (19410252904019, 19410252904022), (19543716266621, 19543716266624), (19677444333183, 19677444333186),
  (19811436346133, 19811436346136), (19945691553704, 19945691553707), (20080209209858, 20080209209861), (20214988574219, 20214988574222),
  (20350028912004, 20350028912007), (20485329493949, 20485329493952), (20620889596249, 20620889596252), (20756708500484, 20756708500487),
  (20892785493563, 20892785493566), (21029119867651, 21029119867654), (21165710920112, 21165710920115), (21302557953448, 21302557953451),
  (21439660275231, 21439660275234), (21577017198052, 21577017198055), (21714628039455, 21714628039458), (21852492121884, 21852492121887),
  (21990608772623, 21990608772626), (22128977323740, 22128977323743), (22267597112037, 22267597112040), (22406467478987, 22406467478990),
  (22545587770686, 22545587770689), (22684957337802, 22684957337805), (22824575535518, 22824575535521), (22964441723486, 22964441723489),
  (23104555265772, 23104555265775), (23244915530812, 23244915530815), (23385521891359, 23385521891362), (23526373724437, 23526373724440),
  (23667470411294, 23667470411297), (23808811337354, 23808811337357), (23950395892175, 23950395892178), (24092223469398, 24092223469401),
  (24234293466709, 24234293466712), (24376605285792, 24376605285795), (24519158332284, 24519158332287), (24661952015737, 24661952015740),
  (24804985749575, 24804985749578), (24948258951049, 24948258951052), (25091771041202, 25091771041205), (25235521444825, 25235521444828),
  (25379509590422, 25379509590425), (25523734910164, 25523734910167), (25668196839858, 25668196839861), (25812894818905, 25812894818908),
  (25957828290266, 25957828290269), (26102996700423, 26102996700426), (26248399499341, 26248399499344), (26394036140438, 26394036140441),
  (26539906080546, 26539906080549)
]

def supportGridAdverse375BLower330B2Span2N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B2Span2N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B2Span2N128 : supportGridAdverse375BLower330B2Span2N128.Valid (69/49:ℚ) (69/49:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (17/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (11306742163/50000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1552980119343/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (61306742163/50000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(61306742163/50000000000:ℚ)) (y:=(2:ℚ)) (p:=(17/5:ℚ)) ⟨61306742163, 50000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13814328551943/10000000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13814328551943/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(17/5:ℚ)) ⟨13814328551943, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (17/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(12359/10000:ℚ),(2150439/1000000:ℚ),(361943/500000:ℚ),(11306742163/50000000000:ℚ),(1552980119343/10000000000000:ℚ)⟩

private def model_Hlawka330_advB2Span2Cap64p29_0 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2204182577470411365666081809585499128086207331859052 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p29_0_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3204428734561608625135514789668041781485252473739296112183620462748216315162632918778804175004650927431886422358050637222846623259172118652503525255028351542846558046408423693262818730260226841832609032276922467692375023113856705732317830990434338 (-2105268627946720354599/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p29_0 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p29_0_0

private theorem support_Hlawka330_advB2Span2Cap64p29_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p29_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p29_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p29_0_0.Valid model_Hlawka330_advB2Span2Cap64p29_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_0) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p29_0_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p29_0 : tree_Hlawka330_advB2Span2Cap64p29_0.Valid model_Hlawka330_advB2Span2Cap64p29_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p29_0_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p29_0.orders model_Hlawka330_advB2Span2Cap64p29_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p29_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p29_0.orders model_Hlawka330_advB2Span2Cap64p29_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p29_0.orders model_Hlawka330_advB2Span2Cap64p29_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p29_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p29_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p29_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p29_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p29_0.signs i (model_Hlawka330_advB2Span2Cap64p29_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p29_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p29_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p29_0 valid_Hlawka330_advB2Span2Cap64p29_0

private def model_Hlawka330_advB2Span2Cap64p29_1 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3226466943479738080764052818222009289763638792157988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p29_1_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2974061077963357002361640963447596605943413066659908783168494816906727859503616619258317567700179269693144798328147547046438233679865207958061068042093176804619893198066372179064040781194920648952328968611336660000512042213210308520863051543109632 (-10883395618356811911/2500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p29_1 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p29_1_0

private theorem support_Hlawka330_advB2Span2Cap64p29_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p29_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p29_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p29_1_0.Valid model_Hlawka330_advB2Span2Cap64p29_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p29_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p29_1 : tree_Hlawka330_advB2Span2Cap64p29_1.Valid model_Hlawka330_advB2Span2Cap64p29_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p29_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p29_1.orders model_Hlawka330_advB2Span2Cap64p29_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p29_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p29_1.orders model_Hlawka330_advB2Span2Cap64p29_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p29_1.orders model_Hlawka330_advB2Span2Cap64p29_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p29_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p29_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p29_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p29_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p29_1.signs i (model_Hlawka330_advB2Span2Cap64p29_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p29_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p29_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p29_1 valid_Hlawka330_advB2Span2Cap64p29_1

private def model_Hlawka330_advB2Span2Cap64p29_2 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2192268035207235986884633082003063354230549200796268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p29_2_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 837554613225981184980918782690319202783144098382911610433055124040283431984875905357300450729727560767603483680846689906731205336779801322971726399390990938821054276556047815125665298114792012298834012006778415098416578283213434914 (-543059763856088921703/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p29_2 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p29_2_0

private theorem support_Hlawka330_advB2Span2Cap64p29_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p29_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p29_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p29_2_0.Valid model_Hlawka330_advB2Span2Cap64p29_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p29_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p29_2 : tree_Hlawka330_advB2Span2Cap64p29_2.Valid model_Hlawka330_advB2Span2Cap64p29_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p29_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p29_2.orders model_Hlawka330_advB2Span2Cap64p29_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p29_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p29_2.orders model_Hlawka330_advB2Span2Cap64p29_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p29_2.orders model_Hlawka330_advB2Span2Cap64p29_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p29_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p29_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p29_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p29_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p29_2.signs i (model_Hlawka330_advB2Span2Cap64p29_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p29_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p29_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p29_2 valid_Hlawka330_advB2Span2Cap64p29_2

private def model_Hlawka330_advB2Span2Cap64p29_3 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p29_3_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 827738205514315466084722776988666100665123632089425224085657697241344548967064053491158750402131844338163888081363087160787336003932738767788625407811234843943534572317494199282009321724178416187503147660527269415241920144014942242 (-429355939199416648047/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p29_3 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p29_3_0

private theorem support_Hlawka330_advB2Span2Cap64p29_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p29_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p29_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p29_3_0.Valid model_Hlawka330_advB2Span2Cap64p29_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p29_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p29_3 : tree_Hlawka330_advB2Span2Cap64p29_3.Valid model_Hlawka330_advB2Span2Cap64p29_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p29_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p29_3.orders model_Hlawka330_advB2Span2Cap64p29_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p29_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p29_3.orders model_Hlawka330_advB2Span2Cap64p29_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p29_3.orders model_Hlawka330_advB2Span2Cap64p29_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p29_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p29_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p29_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p29_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p29_3.signs i (model_Hlawka330_advB2Span2Cap64p29_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p29_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p29_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p29_3 valid_Hlawka330_advB2Span2Cap64p29_3

private def model_Hlawka330_advB2Span2Cap64p29_4 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 272957339081583788864046464296927113783390709546524893566421137329515827522948 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p29_4_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3576307285584396753628002347846141531341881352339624630951227833539311504633159571861487793144372708718698318155753564488577641581602838537528358615696041581453028706418125308243006758137787361355714902214338927340729797365159136595782831294119970 (-10460013252002199867/2500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p29_4 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p29_4_0

private theorem support_Hlawka330_advB2Span2Cap64p29_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p29_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p29_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p29_4_0.Valid model_Hlawka330_advB2Span2Cap64p29_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p29_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p29_4 : tree_Hlawka330_advB2Span2Cap64p29_4.Valid model_Hlawka330_advB2Span2Cap64p29_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p29_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p29_4.orders model_Hlawka330_advB2Span2Cap64p29_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p29_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p29_4.orders model_Hlawka330_advB2Span2Cap64p29_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p29_4.orders model_Hlawka330_advB2Span2Cap64p29_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p29_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p29_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p29_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p29_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p29_4.signs i (model_Hlawka330_advB2Span2Cap64p29_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p29_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p29_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p29_4 valid_Hlawka330_advB2Span2Cap64p29_4

private def model_Hlawka330_advB2Span2Cap64p29_5 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 12496212541733588086990343429607456802209193817228208760503617263689377157499722304808880982451756570848 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p29_5_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 593563121185267848853091103757622868947602547753433493172742018387267902129439160128251785784743476264904099097093286909281312954935141154674902164796416626589685029476672959652147023641994308778731965638991220806989211576619282432 (-10973261613406149/2500000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p29_5 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p29_5_0

private theorem support_Hlawka330_advB2Span2Cap64p29_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p29_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p29_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p29_5_0.Valid model_Hlawka330_advB2Span2Cap64p29_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p29_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p29_5 : tree_Hlawka330_advB2Span2Cap64p29_5.Valid model_Hlawka330_advB2Span2Cap64p29_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p29_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p29_5.orders model_Hlawka330_advB2Span2Cap64p29_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p29_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p29_5.orders model_Hlawka330_advB2Span2Cap64p29_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p29_5.orders model_Hlawka330_advB2Span2Cap64p29_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p29_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p29_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p29_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p29_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p29_5.signs i (model_Hlawka330_advB2Span2Cap64p29_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p29_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p29_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p29_5 valid_Hlawka330_advB2Span2Cap64p29_5

private def model_Hlawka330_advB2Span2Cap64p29_6 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 12907956620291975943801392528649675187703099641303579510226913484735132674762541293077064026595114646124 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p29_6_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 798698078168588975588972576087741078047772689606448115676307524009048998400060180466905342355896751173698006272607751930032167789579922676773973797281867047643068579285239602141898294559036189211008484657913550656605583537393332258 (-161833023027392379/39062500000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p29_6 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p29_6_0

private theorem support_Hlawka330_advB2Span2Cap64p29_6 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p29_6.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p29_6_0_valid : leaf_Hlawka330_advB2Span2Cap64p29_6_0.Valid model_Hlawka330_advB2Span2Cap64p29_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p29_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p29_6 : tree_Hlawka330_advB2Span2Cap64p29_6.Valid model_Hlawka330_advB2Span2Cap64p29_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p29_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_6 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p29_6.orders model_Hlawka330_advB2Span2Cap64p29_6.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p29_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p29_6.orders model_Hlawka330_advB2Span2Cap64p29_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p29_6.orders model_Hlawka330_advB2Span2Cap64p29_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p29_6.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p29_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p29_6.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p29_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p29_6.signs i (model_Hlawka330_advB2Span2Cap64p29_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p29_6 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p29_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p29_6 valid_Hlawka330_advB2Span2Cap64p29_6

private def model_Hlawka330_advB2Span2Cap64p29_7 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 12526203538556574357662990597735244600316311559015083360412602901571623054202421003266456084986343750252 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p29_7_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 780807924979217935381802765728725232841966763379847730678484760654146449627356015516088180487300019491703165272498910770902849257943814919443480778728193032437055216457678863202052741068185704596380043305668904006942943756235362338 (-2025063694019873067351/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p29_7 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p29_7_0

private theorem support_Hlawka330_advB2Span2Cap64p29_7 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p29_7.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p29_7_0_valid : leaf_Hlawka330_advB2Span2Cap64p29_7_0.Valid model_Hlawka330_advB2Span2Cap64p29_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p29_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p29_7 : tree_Hlawka330_advB2Span2Cap64p29_7.Valid model_Hlawka330_advB2Span2Cap64p29_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p29_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_7 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p29_7.orders model_Hlawka330_advB2Span2Cap64p29_7.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p29_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p29_7.orders model_Hlawka330_advB2Span2Cap64p29_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p29_7.orders model_Hlawka330_advB2Span2Cap64p29_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p29_7.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p29_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p29_7.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p29_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p29_7.signs i (model_Hlawka330_advB2Span2Cap64p29_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p29_7 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p29_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p29_7 valid_Hlawka330_advB2Span2Cap64p29_7

private def model_Hlawka330_advB2Span2Cap64p29_8 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p29_8_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 826564156005808053515876416933440654082426022449718847323930996804517182558674759002174584872667598648933673325968638513846122557638124724732954033302876335218829445041787611898881471970401986297164936424248294009631293678411481122 (-214373472567011259/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p29_8 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p29_8_0

private theorem support_Hlawka330_advB2Span2Cap64p29_8 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p29_8.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p29_8_0_valid : leaf_Hlawka330_advB2Span2Cap64p29_8_0.Valid model_Hlawka330_advB2Span2Cap64p29_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_8) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p29_8_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p29_8 : tree_Hlawka330_advB2Span2Cap64p29_8.Valid model_Hlawka330_advB2Span2Cap64p29_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p29_8_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_8 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p29_8.orders model_Hlawka330_advB2Span2Cap64p29_8.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p29_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p29_8.orders model_Hlawka330_advB2Span2Cap64p29_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p29_8.orders model_Hlawka330_advB2Span2Cap64p29_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p29_8.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p29_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p29_8.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p29_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p29_8.signs i (model_Hlawka330_advB2Span2Cap64p29_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p29_8 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p29_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p29_8 valid_Hlawka330_advB2Span2Cap64p29_8

private def model_Hlawka330_advB2Span2Cap64p29_9 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2288507882332831911789252008155174143908932194358904 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p29_9_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 688589721504856330074688791069712477749070654457775668668753365513231554044153007304412176833563760916890447139653208244651038125763540406002392527635526428909045952617473498652805958670368409747389323429420001412611594945492054016 (-135400451061663187209/31250000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p29_9 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p29_9_0

private theorem support_Hlawka330_advB2Span2Cap64p29_9 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p29_9.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p29_9_0_valid : leaf_Hlawka330_advB2Span2Cap64p29_9_0.Valid model_Hlawka330_advB2Span2Cap64p29_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_9) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p29_9_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p29_9 : tree_Hlawka330_advB2Span2Cap64p29_9.Valid model_Hlawka330_advB2Span2Cap64p29_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p29_9_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_9 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p29_9.orders model_Hlawka330_advB2Span2Cap64p29_9.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p29_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p29_9.orders model_Hlawka330_advB2Span2Cap64p29_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p29_9.orders model_Hlawka330_advB2Span2Cap64p29_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p29_9.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p29_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p29_9.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p29_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p29_9.signs i (model_Hlawka330_advB2Span2Cap64p29_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p29_9 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p29_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p29_9 valid_Hlawka330_advB2Span2Cap64p29_9
private def cap_Hlawka330_advB2Span2Cap64p29_10_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p29_10_0_valid : cap_Hlawka330_advB2Span2Cap64p29_10_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p29_10_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p29_10_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p29_10_1_valid : cap_Hlawka330_advB2Span2Cap64p29_10_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p29_10_1) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p29_10_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p29_10_2_valid : cap_Hlawka330_advB2Span2Cap64p29_10_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p29_10_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p29_10_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p29_10_3_valid : cap_Hlawka330_advB2Span2Cap64p29_10_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p29_10_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p29_10_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p29_10_4_valid : cap_Hlawka330_advB2Span2Cap64p29_10_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p29_10_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p29_10_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(27118007/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p29_10_5_valid : cap_Hlawka330_advB2Span2Cap64p29_10_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p29_10_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p29_10_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(24557683/50000000:ℚ),(6788577/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p29_10_6_valid : cap_Hlawka330_advB2Span2Cap64p29_10_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p29_10_6) (p:=(17/5:ℚ)) (caps:=![⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p29_10_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p29_10_7_valid : cap_Hlawka330_advB2Span2Cap64p29_10_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p29_10_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p29_10_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p29_10_8_valid : cap_Hlawka330_advB2Span2Cap64p29_10_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p29_10_8) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p29_10 : ChartReplay 128 116 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 438987852000738048070796433540536513797893150820071011522922843245846374599131102329090468845739825455420789368451783307221716648528808441996872187095757691918462439520523094647777023394494159500675720121138824566789167583373219052656902497404887859757765643058649081133163411245447263947359783167525577606210527402580401573735460294096646402930758340326455439782518895883681723326339825225243176107104403430215690549856071876766603820573535947679219032176708658918232185935517515350673599405221031627088141195274711371797912934075887568201351769632130564469778964180267622661815272170980883753028384407390806906694536693793258826500118636869467461606812686003460199726485845036250224130917900987827847989416873961239107418782602037890587464591575477894816251893442278311302717080933856212648235222889457222826604522414283533493948193170373636088166360781365752464979896003436987382091440500134505091454818331107426494604796687916711277994139174565767753637790420913423144442999636174577887155016112140220094775967194228636700554693805480061632010523439316202659686440335551980164349030268089211561292243210670890389441047517955761663240910640855336841390334513974127308945613296013334143439100066966081115210781133029338734404931151267610287011481710276994777246718300652821282693583207926069270558049312077264680372475531632474353396917184827354417232495535287709531623723682589375664419968435241418762606016537513004258204028307798204012708984113242200293750044220528785923107317314403625920349766806661663670088750799179694029993843257147747961851897116416559840648644597352064604826998063354346855997525997842201523367136262802799811376062470745907801103438838148264640432172896803067979187369754008938469702573912919735468640883413229455822677958004313240477761346942811240416547882057240666395505626500872378886263067681605490991448327596248206310043527056191626237070741904755107055787523287642729839643743096735674758113145904716000144642019393985723718594783688447989768644432228241980212569516252221577566877999742084624442108264550455792298669588683664891270608025733504348581103183150514934771137102875199852345904678216340609231523030290248985963572777077171018700174620691653986911896827443139009084666419307071654349496519405615529652175987116188119379493638079150729604300925603696366040308342912428870436792879711838446900431997947133673029011741159255636386070868438962736579185677034098351429856570863369138443257105332023392355968770055251898897677350222586579057264033885001926993654430433240684398401075781291540310976072583380999165807471376237797147955791502096001844406030859995808278651724745280221349491210377223513600561026039561115802095059347649122171733877692469179072502862456400487669092413745961438293586340810852016315885875228710064366463467577180635448983110144686989762194251282174533844220341673336206440131852706352701922840045428688088848700608146024687176776067524117404221859044612607145782337853259800494824512387728014915096319997999230260776386930939761014 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p29_10_0,cap_Hlawka330_advB2Span2Cap64p29_10_1,cap_Hlawka330_advB2Span2Cap64p29_10_2,cap_Hlawka330_advB2Span2Cap64p29_10_3,cap_Hlawka330_advB2Span2Cap64p29_10_4,cap_Hlawka330_advB2Span2Cap64p29_10_5,cap_Hlawka330_advB2Span2Cap64p29_10_6,cap_Hlawka330_advB2Span2Cap64p29_10_7,cap_Hlawka330_advB2Span2Cap64p29_10_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p29_10_0 : ReplayLeaf 116 9 := (decodeReplayLeaf 11 800164214060469640278345722196578489354341812263307235948375191001705796757300290977497383876933092391088392168186904016681804161300049510814333016724026522870180413696 (-539359478887225204437/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_1 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 3320443043220804039815307737717543608907872584409791237835325501054933867066705394866983862844999292754960242847627090522021069934920509827432924267353894566389906395808648844367503143984783995482063819918251373817820765864518844308649105404920064 (-216676864176804681/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_2 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 2467418022165428245022122128035121780450134096358709021037656461016199267385617735282805004580526927248003411036282970911886078485294927535005562254235838219194270471784202258167116825099077568054415356497160787462414916784837002735980523443126528 (-1077920155969314085101/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_3 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 2427118887156926890445641274307385441392623256571076828137693292411535716541145473602983976675248731464962176786377316281597762623580665582984779649910802515339303680326957925802413419795811657901345513276453515099403346380554305731140977483092224 (-4245070799618819841/976562500000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_4 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 247850123235655522301514946103746227740942055924995318911207418196542990412217807839766209337706947173114575308893894675487137678494754196518937970445534285406223426938368848907083151678102447911488150238973735375278560161281254453088809559458049 (-1098830158156253337789/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_5 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 1201718391721924783640868235024664494200714262768427224529220177751254439483114341586744621843634590022989861993367736732527257444512939134671900094196795616813925893908675438661991139875424747365134712186499818898464842921027344421941620856258817 (-275806660183419508011/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_6 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 524542091008868477210889953183240041375906517750186194878649962994390674631632410040065885907586460297609893776403894808140964483994414620241151751036933791674772857073046108457729333667745319443224479182762217413173378361784750449461366564491393 (-10680489432874796817/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_7 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 751553548405145662177966767598130988700090727681327162626810103046275464975395667397359445161874516928107717787000273876199650014476424534707480090077859818530154765433217889225367653957383217841592026660701056588436097784385587793626116372357249 (-2703700566453228879/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_8 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 1999060855908968077868220945655753546041088136979534032760262025576351953137390169020309256106029716951446518991356015309304839992921199410833775752590377987293207253244146210071110384198828528242707643666501381566670201388083551560177155740991748 (-10975696282978329/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_9 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 1587367434425865394594563134870445838113894663044529550728010840445265788061168079591750390561211092571974152000065974107548067808142549181774731892314650594164609366559789863129254197636103349060950455728281197174475984912913744293264757938913540 (-21459859783827387/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_10 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 1141772264750118825379524233089102972397372037874099629505464117904833747452296366169853575315325335768201782634147261783994071106207753302494261902268367301473025090636397108010450988263138845986735547756549883437069925828166120006936115635945733 (-1094269054995363120651/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_11 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 385851506220125484404188143181794086520148590258941874155370671567081815345962011005535487516340099883524490934845354717514582987155513542007301395041972634709792629319673203969654084796695619148690930503214385577389468928115577451310218487755014 (-219124197883067320911/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_12 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 790269264408220675336972583563731940078661670248855375558843266121268894208008280931903268691773801454424802511784128777234000610710976902663404056890511249501171576256049297697888505811048260414003728199114680269356081684407456599653765466226948 (-214816042717472861409/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_13 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 765155750862661236185661136664855284238381908937907930003350984036097560538488644320170690498584024684925690777900794829333918236599988045369549858698072200669106171800192736532902769615266154177660618029989343186769869242119740180673861818712324 (-106608417770638227/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_14 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 765155750862661236185661136664855284315434680933245415441674105690367375383367678649594221720727104071015321461235986871873502456657884167432669783938379811252867806188314160813766963823554392407993130473287860333826530521051232031059491266429188 (-213216839063635968597/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_15 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 619174109042466381873228857144116207102550278784497279731276380565065267486535905161919430285331075758950938383472742904327903396358129589209744532665888349295738498544066462439287511644970605727806535546282280930176168870212017199611064464879880 (-1095092876804220706191/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_16 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 2946799578174743456059048760933175013399553701198397996029723259351774051743064057008367979698623161938529447145498700970057369559912366781585271519104608670315940146154748123105436963522850235395091114957231323058330535028249151289403381711831296 (-43376785723841907/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_17 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 2276909020919138630796110784241170065206358800382437293171002062620227005797624125716163590941534651949189865922199677152929599208988862427481454853143317944254050751665578043397783553531490482499381114313726715949980294653673806222114138340278400 (-10593241299523401/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_18 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 1537233811630669803558323723389477951654504320128748732799677735747524510032911290396533412609552090496040813407677249184070589218369721590342247725634951763315402301978833167690658175124080438993776610249040560849101583470024436544372565638508674 (-213385545519666933/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_19 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 2052357253393721489761782601801612075231985870418502756101221041087656024892711100505705214360828076378569227126168063380590040500385640607892404923908756310806198923094730115634099537258906162679185967435329194839177143136806107731739026835046664 (-43206505119008997/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_20 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 1731323093829583272205374220558286552315923263467768294321057009191894573374472753139531072983882902960182672969139269819267119963850901684200683258586942597679433219893861967044082959445295877707498115500492291131107629280880180192726506268803200 (-3322813786554101979/781250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_21 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 1174421650435156521462460523772393802378858136425292300382314213776955700307225942939514936350344011963233483743790039994045254235068937732426700126150558150567736692348235622141251786802631488528237787695851947609534233920014278069315440660119809 (-2198760849106886673831/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_22 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 977950949394175613183033206157060004694875010747913099481821507570141823321136298791600957919588388222385747334171050717367756131345534856126231066571321151612328810248327227186646945227632841193002040214162178787459776602193438399244345894437124 (-423471453197202423519/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_10_23 : ReplayLeaf 116 9 := (decodeReplayLeaf 16 1661160292446968900640023907169173318598273889233096607093136921493812045935948089890738993160859229994492332469186209343925849446568139433517045482984672957660038692152967052875592003747672573278881377049868642202306637744508358928117949627560196 (-545185201836620267919/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p29_10 : ChartTree 116 9 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_0)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_1)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_2))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_3)))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_4)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_5)))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_6)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_7))
        (.split 2 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_8)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_9))
            (.split 2 false
              (.split 0 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_10)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_11))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_12)))
          (.split 2 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_13)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_14)))))
    (.split 0 false
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_15)
        (.split 2 false
          (.split 0 true
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_16)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_17))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_18))
          (.split 2 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_19)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_20))))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_21)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_22)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p29_10_23))))

private theorem support_Hlawka330_advB2Span2Cap64p29_10 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p29_10.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_0_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_0.Valid model_Hlawka330_advB2Span2Cap64p29_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p29_10_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_1_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_1.Valid model_Hlawka330_advB2Span2Cap64p29_10 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p29_10_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_2_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_2.Valid model_Hlawka330_advB2Span2Cap64p29_10 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p29_10_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_3_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_3.Valid model_Hlawka330_advB2Span2Cap64p29_10 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p29_10_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_4_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_4.Valid model_Hlawka330_advB2Span2Cap64p29_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p29_10_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_5_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_5.Valid model_Hlawka330_advB2Span2Cap64p29_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p29_10_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_6_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_6.Valid model_Hlawka330_advB2Span2Cap64p29_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p29_10_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_7_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_7.Valid model_Hlawka330_advB2Span2Cap64p29_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p29_10_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_8_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_8.Valid model_Hlawka330_advB2Span2Cap64p29_10 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p29_10_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_9_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_9.Valid model_Hlawka330_advB2Span2Cap64p29_10 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p29_10_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_10_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_10.Valid model_Hlawka330_advB2Span2Cap64p29_10 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p29_10_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_11_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_11.Valid model_Hlawka330_advB2Span2Cap64p29_10 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p29_10_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_12_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_12.Valid model_Hlawka330_advB2Span2Cap64p29_10 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p29_10_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_13_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_13.Valid model_Hlawka330_advB2Span2Cap64p29_10 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p29_10_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_14_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_14.Valid model_Hlawka330_advB2Span2Cap64p29_10 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p29_10_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_15_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_15.Valid model_Hlawka330_advB2Span2Cap64p29_10 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p29_10_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_16_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_16.Valid model_Hlawka330_advB2Span2Cap64p29_10 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p29_10_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_17_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_17.Valid model_Hlawka330_advB2Span2Cap64p29_10 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p29_10_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_18_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_18.Valid model_Hlawka330_advB2Span2Cap64p29_10 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p29_10_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_19_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_19.Valid model_Hlawka330_advB2Span2Cap64p29_10 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p29_10_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_20_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_20.Valid model_Hlawka330_advB2Span2Cap64p29_10 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p29_10_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_21_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_21.Valid model_Hlawka330_advB2Span2Cap64p29_10 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p29_10_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_22_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_22.Valid model_Hlawka330_advB2Span2Cap64p29_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p29_10_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_10_23_valid : leaf_Hlawka330_advB2Span2Cap64p29_10_23.Valid model_Hlawka330_advB2Span2Cap64p29_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p29_10_23 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p29_10 : tree_Hlawka330_advB2Span2Cap64p29_10.Valid model_Hlawka330_advB2Span2Cap64p29_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p29_10_0_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p29_10_1_valid,leaf_Hlawka330_advB2Span2Cap64p29_10_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p29_10_3_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p29_10_4_valid,leaf_Hlawka330_advB2Span2Cap64p29_10_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p29_10_6_valid,leaf_Hlawka330_advB2Span2Cap64p29_10_7_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p29_10_8_valid,leaf_Hlawka330_advB2Span2Cap64p29_10_9_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p29_10_10_valid,leaf_Hlawka330_advB2Span2Cap64p29_10_11_valid⟩,leaf_Hlawka330_advB2Span2Cap64p29_10_12_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p29_10_13_valid,leaf_Hlawka330_advB2Span2Cap64p29_10_14_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p29_10_15_valid,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p29_10_16_valid,leaf_Hlawka330_advB2Span2Cap64p29_10_17_valid⟩,leaf_Hlawka330_advB2Span2Cap64p29_10_18_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p29_10_19_valid,leaf_Hlawka330_advB2Span2Cap64p29_10_20_valid⟩⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p29_10_21_valid,⟨leaf_Hlawka330_advB2Span2Cap64p29_10_22_valid,leaf_Hlawka330_advB2Span2Cap64p29_10_23_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_10 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p29_10.orders model_Hlawka330_advB2Span2Cap64p29_10.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p29_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p29_10.orders model_Hlawka330_advB2Span2Cap64p29_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p29_10.orders model_Hlawka330_advB2Span2Cap64p29_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p29_10.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_8_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p29_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p29_10.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p29_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p29_10.signs i (model_Hlawka330_advB2Span2Cap64p29_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p29_10 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p29_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p29_10 valid_Hlawka330_advB2Span2Cap64p29_10
private def cap_Hlawka330_advB2Span2Cap64p29_11_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p29_11_4_valid : cap_Hlawka330_advB2Span2Cap64p29_11_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p29_11_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p29_11 : ChartReplay 128 105 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 692804381696424567817831883895635058513417325904334471946014732227349013172468877395950552897493786349681081371450442545294367140362500988823177377954915455516057672575466566745531493177380676076452364106802909120794247035218436225696049013621544118830391868011182975121033173435678492984231181280705977846564867275381021047846018087798939452348784369570210191699231403763969958894507872672358990493803676277076771840898604749354248097846688501843601116023435288834441189145979965767960500681567545667906331320866610804435762574782251512597688485780952494792116474668998692034410740067102812936238166367579743765721502490964117846564722555012296473774064573810689538067489557432440244857083649333090167142431820510367991413412538020746246703866322828903379486966791091632412961631774709093222359076975803978108019978321044120287127228731030950389412801920793005728109916365197998195090884328889736747569267424871977193494600549532095660899074917903672388110208680248727406854406003879700926525447685722469599472013742456421612156201903301121689572791930258216844157579276651435423033407215608513322696050957915110710619160267455344680773704503174142527487280692826893888676873155886290574694257988791478624409811574087871128385016004096255953144275957734444557166551649494294541254202343765621110185054102387196304583307581288807285182614898393714226947104948930201827802605874798021545725836582920081478749988450478933572863361096383998453791475188650404837640210660112009553966382033856186271048980852173307269037548017854062777680522045030824342021228057612798565034969139662830795288063533981183784485881543477330883422150779983778605887975181618060452502113809031452070723975885344083542319627782455692104244253548644661863429744196013347066274776600363140802462251298447567489488149938431666506411075597059772172254711769490247219973053846572729176881699653148836838001849303679608634905748374984813999919130147397103586601113892763972305644311747127471515573121047063588905713830131159854380543884178829038924928452224987630296890478742729863414742469982790332698537816444306319067590641969614199637866340415873787074404153565551077988492819843314845002437278457929001305757130072497340045544911940877970648034342737096141637589198661905485671649459518005585158263891173378565760834247708041776938143404625566403775239870123243479808522283675241272721480820886621068865359147423559245967656800918174216660194651593704597291041929653021237616903503480757321487643366932081048784917193203534699775584796677678708473393900737744555308732115364281075341019916806749049320433619945733584633618088156663613158523004069053684702788071821186635863480204866018194140606520194748679259542647703125101416452026726985609112 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p29_10_0,cap_Hlawka330_advB2Span2Cap64p29_10_1,cap_Hlawka330_advB2Span2Cap64p29_10_2,cap_Hlawka330_advB2Span2Cap64p29_10_3,cap_Hlawka330_advB2Span2Cap64p29_11_4,cap_Hlawka330_advB2Span2Cap64p29_10_4,cap_Hlawka330_advB2Span2Cap64p29_10_5,cap_Hlawka330_advB2Span2Cap64p29_10_6,cap_Hlawka330_advB2Span2Cap64p29_10_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p29_11_0 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 56788458199377922015838166152088271525366231960957948320667320407878572068709808764368575508346697327104098891988920804665205726529613802379328422562362192915025069987424068213543061736960942085125955254496930244729156574161791109144422003441920 (-2155092243847098430851/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_1 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 421543876757311649141652829845397730039235196477649862663628526170097961196192174672666335349078012615650675149774466147484252498763448757856169079572539584479713156875049011068177849683352221048078414885044895338256049801708213399023466824392833 (-1097600862679478451/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_2 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3282604457631897970506988775180116697359691577081060699013139381550654606550482231687572499446211735319480971084299160737176772978689701905992282232003774445326404028897750918095518844171238235137512224393096205067168203959177393794385300736639232 (-217959109663619739/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_3 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 1934412736884726904390353161598125844276216354054415573758371460897592440155899341575145926917727653928840503554119554524895309565033153596197895061203661243927144486939820878133863485408395202162868786822414561046848430259788736199806945703952640 (-217245153097622822997/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_4 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 1608612561910824651385008114544808314361526050458236219448509912860372824063845769614890152620646746536694762891040607355655131885588573010391991066219161077630344538281987619016522859962972708776891390380089684803227742600578957924896321872265472 (-27404831844860377761/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_5 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 1233070431848864633588095962651124185143678371299286661422749445754205141393662767516032795899946804069073722889681350357212607091243257254221482703262161112030104579541136901357243914408644712936109584691813659291873117158782073209865315398775041 (-549535796963411210631/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_6 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 1988127604369006458792782729958234007093252526343703015125300097979509567713105693154060513552451090472569087938227511887282561437806934334722717366030213161772949283885175800704609835163138499633483902462389688302606635104274117233748588045328641 (-43356333377488401/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_7 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 883868365331075111318594012662142460986128596628077562973713430127035825640516887544540076870501419956052024891730145918854733954623003277609028834328072462765352815110921483483885056412115838675687318154864974595033273767984279077382393445679361 (-220678370108722976007/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_8 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 571879497579794608469755120040125856680169389414333943732524956354343302554833950221809209516457397337314148780460235426076766062944985694463808250146911442739481365321364013549595169609023107157396303303426141681426999934412128031812058892263553 (-2131776500885134745199/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_9 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 562579050027153667654306075387018039471374880682425099461770333959348400527779955624751174709233201645723387603138860708714346153131814157533918050804340416547868895512461285458231125079085662181636905130784683821746248040385198560178051786526849 (-2166570879580228230027/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_10 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 1518214889323694137419806779130548899504551195666661051601040310936664262881421761574480178081819685291173029212610287335127766459063382620411041527299005559825184698485723790626854476396772973594112241454292772012102889399996146974079603956973829 (-1097901122853873199233/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_11 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 583798625472430516759244560481673793686429927652805732924962977028206126303379895716203643037535991516132916157828978042325127743568286124594158814926166463827093988918534246397210374920740359634058436854327215007015071480360862666542494196576518 (-273671707436196480321/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_12 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 1603182297657048624075768446796674046749458766818266261758250715597945307144886542591681197610269423937957423964679329175114143162686985365488476206762112646562016647551221307448791431155914017141268233306517526364945959603268469031502065190637831 (-2189917710673759229289/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_13 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 1785936111601653897269165596456100875767814191212599422434033051058085428652285679270534194138567127455616298798720910391465749355453306424355874910693230661349227694556799560739176974561275458688817382604984389519820653109122897271945749593522437 (-532040367884792370873/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_14 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 953621318248450114043677450732184286805178366968245129762592564839164552871378165277461966895589622856374677096437588319476483730276322595212602271331807054233597031211763059757153550901656669527768588311287970744245750102803253239136890704466181 (-217233588067440371643/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_15 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 847490074902969289440117368192461662826374744311225690832394948263024759986458221926825343369622193818470730662028607468008316741801853946761590165817885413605332823062282921200876305940963790596046958924244658850148382179523653179163398689435912 (-219965574115134429/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_16 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 2670871436664203848651027809072421872408335940218401114622900557157163481955044073412102348023389079551508985764114580400010693782259966003654567508500648700099717355248010287138270227855037362425563885275154301447622647755554076528919788201115904 (-2188240669139161158039/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_17 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 788801389590388677629999972291884585026442495623504617722025774235068211099057875631903677372301846519720231908271509946467171959652042579202267047856354877802754913188165949207165072212325757354173468176883377431791233333793913100090872851460225 (-439897849203766921821/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_18 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 383056774670945051586345828055074305449303126507370528280428783572240057544028495249569301815447089418428403372420583001832405471914806938746516958274052040416387924973841938354050956003820236443464779536236798543724943466288907219273230753923330 (-27213040464416551053/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_19 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 752980216977536729067216538218803881791744877040418436575676309720849560635332457996687280381991671720608042647723829579922399394607385026951956256555304092549535265151348526768276662471307371568801977335363651868871569306965842696025823454298242 (-10679063336663587989/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p29_11_20 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 199141371774586295915124855604360068967298667659532519781851968541279198450909353481311914258897250536113795093410853063023467677979311774990426039366338522795891749790237595383931507236008896702820483289905885583644868944247259360074829867188485 (-108395898091903831989/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p29_11 : ChartTree 105 9 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_1))
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_2)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_3))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_4))
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_5)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_6))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_7))))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_8)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_9))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_10)
          (.split 2 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_11)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_12))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_13))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_14)))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_15)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_16)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_17)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_18)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_19)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p29_11_20))))

private theorem support_Hlawka330_advB2Span2Cap64p29_11 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p29_11.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_0_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_0.Valid model_Hlawka330_advB2Span2Cap64p29_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p29_11_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_1_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_1.Valid model_Hlawka330_advB2Span2Cap64p29_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p29_11_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_2_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_2.Valid model_Hlawka330_advB2Span2Cap64p29_11 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p29_11_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_3_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_3.Valid model_Hlawka330_advB2Span2Cap64p29_11 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p29_11_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_4_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_4.Valid model_Hlawka330_advB2Span2Cap64p29_11 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p29_11_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_5_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_5.Valid model_Hlawka330_advB2Span2Cap64p29_11 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p29_11_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_6_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_6.Valid model_Hlawka330_advB2Span2Cap64p29_11 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p29_11_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_7_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_7.Valid model_Hlawka330_advB2Span2Cap64p29_11 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p29_11_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_8_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_8.Valid model_Hlawka330_advB2Span2Cap64p29_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p29_11_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_9_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_9.Valid model_Hlawka330_advB2Span2Cap64p29_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p29_11_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_10_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_10.Valid model_Hlawka330_advB2Span2Cap64p29_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p29_11_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_11_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_11.Valid model_Hlawka330_advB2Span2Cap64p29_11 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p29_11_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_12_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_12.Valid model_Hlawka330_advB2Span2Cap64p29_11 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p29_11_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_13_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_13.Valid model_Hlawka330_advB2Span2Cap64p29_11 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p29_11_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_14_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_14.Valid model_Hlawka330_advB2Span2Cap64p29_11 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p29_11_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_15_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_15.Valid model_Hlawka330_advB2Span2Cap64p29_11 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p29_11_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_16_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_16.Valid model_Hlawka330_advB2Span2Cap64p29_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p29_11_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_17_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_17.Valid model_Hlawka330_advB2Span2Cap64p29_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p29_11_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_18_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_18.Valid model_Hlawka330_advB2Span2Cap64p29_11 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p29_11_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_19_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_19.Valid model_Hlawka330_advB2Span2Cap64p29_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p29_11_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p29_11_20_valid : leaf_Hlawka330_advB2Span2Cap64p29_11_20.Valid model_Hlawka330_advB2Span2Cap64p29_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p29_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p29_11_20 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p29_11 : tree_Hlawka330_advB2Span2Cap64p29_11.Valid model_Hlawka330_advB2Span2Cap64p29_11 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p29_11_0_valid,leaf_Hlawka330_advB2Span2Cap64p29_11_1_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p29_11_2_valid,leaf_Hlawka330_advB2Span2Cap64p29_11_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p29_11_4_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p29_11_5_valid,leaf_Hlawka330_advB2Span2Cap64p29_11_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p29_11_7_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p29_11_8_valid,leaf_Hlawka330_advB2Span2Cap64p29_11_9_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p29_11_10_valid,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p29_11_11_valid,leaf_Hlawka330_advB2Span2Cap64p29_11_12_valid⟩,leaf_Hlawka330_advB2Span2Cap64p29_11_13_valid⟩,leaf_Hlawka330_advB2Span2Cap64p29_11_14_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p29_11_15_valid,⟨leaf_Hlawka330_advB2Span2Cap64p29_11_16_valid,leaf_Hlawka330_advB2Span2Cap64p29_11_17_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p29_11_18_valid,⟨leaf_Hlawka330_advB2Span2Cap64p29_11_19_valid,leaf_Hlawka330_advB2Span2Cap64p29_11_20_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_11 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p29_11.orders model_Hlawka330_advB2Span2Cap64p29_11.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p29_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p29_11.orders model_Hlawka330_advB2Span2Cap64p29_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p29_11.orders model_Hlawka330_advB2Span2Cap64p29_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p29_11.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p29_11_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p29_10_7_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p29_11.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p29_11.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p29_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p29_11.signs i (model_Hlawka330_advB2Span2Cap64p29_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p29_11 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p29_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p29_11 valid_Hlawka330_advB2Span2Cap64p29_11
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 12) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 12 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 12 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,true,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_10 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p29_11 p ha hb X h

#print axioms solution
