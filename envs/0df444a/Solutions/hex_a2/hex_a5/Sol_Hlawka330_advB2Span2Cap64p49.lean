-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p49
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:46:33.402213+00:00
-- url     : https://prove2.me/submissions/bf25abf5-efd7-49a3-a4bd-86a8933b2f93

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

private def model_Hlawka330_advB2Span2Cap64p49_0 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_0_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2750784229588120675949734111922317400359633911986763461156502450161107212980287801149241690764366623876894953464756935229866564788041694198876116480036179652412970627538003756740760556068552665379950863987676476019659375425928834756888831155941377 (-1099867937162075550639/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_0 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_0_0

private theorem support_Hlawka330_advB2Span2Cap64p49_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_0_0.Valid model_Hlawka330_advB2Span2Cap64p49_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_0) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_0_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_0 : tree_Hlawka330_advB2Span2Cap64p49_0.Valid model_Hlawka330_advB2Span2Cap64p49_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_0_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_0.orders model_Hlawka330_advB2Span2Cap64p49_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_0.orders model_Hlawka330_advB2Span2Cap64p49_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_0.orders model_Hlawka330_advB2Span2Cap64p49_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_0.signs i (model_Hlawka330_advB2Span2Cap64p49_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_0 valid_Hlawka330_advB2Span2Cap64p49_0

private def model_Hlawka330_advB2Span2Cap64p49_1 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_1_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2157081363365345462886102954345552444334796354604380326162513172386438276331992318927073742454724243741770095580104105415057757108949331705014967357863925532816246997111634671765036162485058541951340671237488159719046832655872674552925692552040449 (-1099867947162075550639/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_1 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_1_0

private theorem support_Hlawka330_advB2Span2Cap64p49_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_1_0.Valid model_Hlawka330_advB2Span2Cap64p49_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_1 : tree_Hlawka330_advB2Span2Cap64p49_1.Valid model_Hlawka330_advB2Span2Cap64p49_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_1.orders model_Hlawka330_advB2Span2Cap64p49_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_1.orders model_Hlawka330_advB2Span2Cap64p49_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_1.orders model_Hlawka330_advB2Span2Cap64p49_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_1.signs i (model_Hlawka330_advB2Span2Cap64p49_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_1 valid_Hlawka330_advB2Span2Cap64p49_1

private def model_Hlawka330_advB2Span2Cap64p49_2 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_2_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2157081363365345462886102954345552444334796354602716311679843851125489382760588284695278384998416831777635529240282141216280486680300450267523500650386697726000724773853524741368282462996454492350713596616219113175652978365093150661246953425047586 (-1099867936104587290761/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_2 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_2_0

private theorem support_Hlawka330_advB2Span2Cap64p49_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_2_0.Valid model_Hlawka330_advB2Span2Cap64p49_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_2 : tree_Hlawka330_advB2Span2Cap64p49_2.Valid model_Hlawka330_advB2Span2Cap64p49_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_2.orders model_Hlawka330_advB2Span2Cap64p49_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_2.orders model_Hlawka330_advB2Span2Cap64p49_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_2.orders model_Hlawka330_advB2Span2Cap64p49_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_2.signs i (model_Hlawka330_advB2Span2Cap64p49_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_2 valid_Hlawka330_advB2Span2Cap64p49_2
private def cap_Hlawka330_advB2Span2Cap64p49_3_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p49_3_0_valid : cap_Hlawka330_advB2Span2Cap64p49_3_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p49_3_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p49_3_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p49_3_1_valid : cap_Hlawka330_advB2Span2Cap64p49_3_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p49_3_1) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p49_3_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p49_3_2_valid : cap_Hlawka330_advB2Span2Cap64p49_3_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p49_3_2) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p49_3_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p49_3_3_valid : cap_Hlawka330_advB2Span2Cap64p49_3_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p49_3_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p49_3_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p49_3_4_valid : cap_Hlawka330_advB2Span2Cap64p49_3_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p49_3_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p49_3_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p49_3_5_valid : cap_Hlawka330_advB2Span2Cap64p49_3_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p49_3_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p49_3 : ChartReplay 128 25 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 82956729071626030484230068118926210502447254726367513252793340230507629456115185768009724001601964168884761739131384082178636542992662329575662147625837096353683292369386805921363568840475260435150715419944617848040081075712955608109468172949170514855053533001912600952291455607071627915103102071559198448931438918434655223403834431109165352810615119299930638512801207984464706373033088416917415864937088784291558689267356917655187426061454779039375656988342472451336414952842961103460191908062684141030572314736746252149693947120508297606275317714494933058552296474381479577115856039327263674796729805756393246682548052000571478882244076159017275 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p49_3_0,cap_Hlawka330_advB2Span2Cap64p49_3_1,cap_Hlawka330_advB2Span2Cap64p49_3_2,cap_Hlawka330_advB2Span2Cap64p49_3_3,cap_Hlawka330_advB2Span2Cap64p49_3_4,cap_Hlawka330_advB2Span2Cap64p49_3_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_3_0 : ReplayLeaf 25 6 := (decodeReplayLeaf 16 2637438350907851559580439729495928570381646187148558784727914463646474597821869004788189353247173626423918415802612674245737494243469409770477209681413979316812620553852237671642084681003351214273224787366383366547176366208819065260103187782647937 (-275502107237103643587/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_3_1 : ReplayLeaf 25 6 := (decodeReplayLeaf 16 2929086414584700445298900293467849742622257711424273827347776199967897580952415618542482187582424404346134096861698012437155268605143492152517679490268376672387392028247598022638457543786361786403314556114366016569226848956762259374874239263793283 (-2198499075020842780401/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_3_2 : ReplayLeaf 25 6 := (decodeReplayLeaf 16 1760160589248180544537438878563296330569988374909853446174942995829828469356586325059087794739222709175978406075145949807098092649974730967179297907520356835057551080872676764993043675523752965224377678849254260281029616162698757080655598409703682 (-2207695637272938236109/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_3_3 : ReplayLeaf 25 6 := (decodeReplayLeaf 16 1649515126178572099307551713438335146629480644213942407479438371541568350837514363323545504097206104351427157143080028863204425949956023532790615886893077410122192445565623372818220371615479571695399060087439898971463809908343191243440205014450434 (-2176126149149077866567/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_3_4 : ReplayLeaf 25 6 := (decodeReplayLeaf 16 3214079304965838518230281694811961853540019638227107907558738200189382090148939760590809741118847729905231988327048466016573394771584377697961909890597422331202823053463411716989442077890382785788305739050495934811792788401732445843396893099184257 (-53764330191669951/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_3_5 : ReplayLeaf 25 6 := (decodeReplayLeaf 16 2569907878457273654692005495208111579211629385471820200191638956806373725086818303375015363342332605851151740123848678440517329876474129107091209337848620832557059352126089732042113942609531887750248154544367346722583785034497180386019270558720136 (-137015270041662598683/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_3_6 : ReplayLeaf 25 6 := (decodeReplayLeaf 16 1649515126178572099307551713438335146629480644213942407479438367410057358801856203939809992629303791268967454223580062339363580740446013818914325790499137243299473302878652512265360110886703013640525937304936646188010376499020999040668972599689474 (-2176126162608439499049/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_3 : ChartTree 25 6 :=
  .split 0 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p49_3_0)
    (.split 2 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p49_3_1)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p49_3_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p49_3_3)))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p49_3_4)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p49_3_5)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p49_3_6))))

private theorem support_Hlawka330_advB2Span2Cap64p49_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_3_0.Valid model_Hlawka330_advB2Span2Cap64p49_3 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p49_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_3_1_valid : leaf_Hlawka330_advB2Span2Cap64p49_3_1.Valid model_Hlawka330_advB2Span2Cap64p49_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p49_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_3_2_valid : leaf_Hlawka330_advB2Span2Cap64p49_3_2.Valid model_Hlawka330_advB2Span2Cap64p49_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p49_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_3_3_valid : leaf_Hlawka330_advB2Span2Cap64p49_3_3.Valid model_Hlawka330_advB2Span2Cap64p49_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p49_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_3_4_valid : leaf_Hlawka330_advB2Span2Cap64p49_3_4.Valid model_Hlawka330_advB2Span2Cap64p49_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p49_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_3_5_valid : leaf_Hlawka330_advB2Span2Cap64p49_3_5.Valid model_Hlawka330_advB2Span2Cap64p49_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p49_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_3_6_valid : leaf_Hlawka330_advB2Span2Cap64p49_3_6.Valid model_Hlawka330_advB2Span2Cap64p49_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p49_3_6 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_3 : tree_Hlawka330_advB2Span2Cap64p49_3.Valid model_Hlawka330_advB2Span2Cap64p49_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p49_3_0_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p49_3_1_valid,⟨leaf_Hlawka330_advB2Span2Cap64p49_3_2_valid,leaf_Hlawka330_advB2Span2Cap64p49_3_3_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p49_3_4_valid,⟨leaf_Hlawka330_advB2Span2Cap64p49_3_5_valid,leaf_Hlawka330_advB2Span2Cap64p49_3_6_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_3.orders model_Hlawka330_advB2Span2Cap64p49_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_3.orders model_Hlawka330_advB2Span2Cap64p49_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_3.orders model_Hlawka330_advB2Span2Cap64p49_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p49_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_3.signs i (model_Hlawka330_advB2Span2Cap64p49_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_3 valid_Hlawka330_advB2Span2Cap64p49_3
private def cap_Hlawka330_advB2Span2Cap64p49_4_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p49_4_2_valid : cap_Hlawka330_advB2Span2Cap64p49_4_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p49_4_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p49_4 : ChartReplay 128 18 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 5094950396532413735855350276383681774040554777091115953350594142252697410165013964655025914406788840485209684570919389237375235163974428866803958383315264831530072709921037251111645729997104256909167168208789633520611014900326286446160547057015641634113040935354128282318082686055476192428396200912274773003478371747044970430703828508316584115986683768059133779550217997593202849068250095290047524369767851835568517206058479383926003835856092175774278820484108231949 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p49_3_0,cap_Hlawka330_advB2Span2Cap64p49_3_5,cap_Hlawka330_advB2Span2Cap64p49_4_2,cap_Hlawka330_advB2Span2Cap64p49_3_1,cap_Hlawka330_advB2Span2Cap64p49_3_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_4_0 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 2485792335014650402255340252047198577469450965774814020837764348540572062302322969579211154772616322541206085373905646318350990794292941359042364875369349561001827193777885864066095003927173886200406555606828883829860946970487125599481143364649089 (-2198355045399443548143/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_4_1 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 2012721533727428487359626093381854411097206560663425642366469963306636160599046862999636685214945462596204010004775421048797707139465991018052290792728980437675638401567489998295585958120773617343758417129196814385215929644725273999493124922986753 (-2205530982746572239969/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_4_2 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 2836196962307251608695490860054222210382655618966386923928734392775385484580714986213032905947974181937159293672971988417743920692052405257494494741337979140182402083478066176369035935331703483997561151615629317336932253961692686705774593800966273 (-1087193530136130470403/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_4_3 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 1737197249887911302575372343886516923001955055608625042563403173163493137766102608888075769155082152823927666250042629862468561343942868150768159525527492169520819961268947830380394626870149591287812087412822356916674324415586067991779577415020804 (-220219625824445846907/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_4 : ChartTree 18 5 :=
  .split 0 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p49_4_0)
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p49_4_1)
      (.split 0 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p49_4_2)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p49_4_3)))

private theorem support_Hlawka330_advB2Span2Cap64p49_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_4_0.Valid model_Hlawka330_advB2Span2Cap64p49_4 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_4) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p49_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_4_1_valid : leaf_Hlawka330_advB2Span2Cap64p49_4_1.Valid model_Hlawka330_advB2Span2Cap64p49_4 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p49_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_4_2_valid : leaf_Hlawka330_advB2Span2Cap64p49_4_2.Valid model_Hlawka330_advB2Span2Cap64p49_4 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p49_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_4_3_valid : leaf_Hlawka330_advB2Span2Cap64p49_4_3.Valid model_Hlawka330_advB2Span2Cap64p49_4 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p49_4_3 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_4 : tree_Hlawka330_advB2Span2Cap64p49_4.Valid model_Hlawka330_advB2Span2Cap64p49_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p49_4_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p49_4_1_valid,⟨leaf_Hlawka330_advB2Span2Cap64p49_4_2_valid,leaf_Hlawka330_advB2Span2Cap64p49_4_3_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_4.orders model_Hlawka330_advB2Span2Cap64p49_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_4.orders model_Hlawka330_advB2Span2Cap64p49_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_4.orders model_Hlawka330_advB2Span2Cap64p49_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_4_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_2_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p49_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_4.signs i (model_Hlawka330_advB2Span2Cap64p49_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_4 valid_Hlawka330_advB2Span2Cap64p49_4
private def cap_Hlawka330_advB2Span2Cap64p49_5_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p49_5_0_valid : cap_Hlawka330_advB2Span2Cap64p49_5_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p49_5_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p49_5_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p49_5_6_valid : cap_Hlawka330_advB2Span2Cap64p49_5_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p49_5_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p49_5 : ChartReplay 128 46 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 261391439955892358727629269334156022129731455439338508882553189358112182464590009741369344826603376354651018965384104743420191413184887183504626614120177505260680961607931127662317432289298795721955623419872668610196975191164977094219707990585779077794557494283219530661082827191293166496844716864718536771285102042233869220033457820221580365268583139193786117194303440443111162843965598838366012573829625068806615239458904767651409014309796855222370967472571852614401091454257532406257547339774753593538501018721055300108986735988747556321094587365227261958359829200297072276840779310919123279441923498736782484873431168544406927261425592860377932044957859081886625576560721814413603649554539564852508603515534961833912216331705052173283187617484390338890296588698448118871662364654088678624180976039717049121274238590741237749010781534246438535241605993268114747703230408732632033804513011300734353537898154037703919412012025062709516159532333782506611897531461862132830372921070437814965784111994751068951397768555707132786053708451642663900823385368573256453963545483959722439333441070748526102957574316277536317196062147855601304538352811464073113698621501475059844638470270600934623885 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p49_5_0,cap_Hlawka330_advB2Span2Cap64p49_3_0,cap_Hlawka330_advB2Span2Cap64p49_3_3,cap_Hlawka330_advB2Span2Cap64p49_3_5,cap_Hlawka330_advB2Span2Cap64p49_3_1,cap_Hlawka330_advB2Span2Cap64p49_3_4,cap_Hlawka330_advB2Span2Cap64p49_5_6,cap_Hlawka330_advB2Span2Cap64p49_3_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_5_0 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 1963176337159003214275836396731127387587277616125389493057602378255304710173072106398287826834167304803093423595717107839752782531982868110236240086788834620580253727837404572358970358204280287114169612004743747875210879455079183359905167944732928 (-273958220993909112327/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_5_1 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 2406570905790311371402544242213690015503536280909811184355858030127144391945727886331569178527774697174312381888470273093017325555707487475430734491032949262730297211883019593944660179553152870911609999170789089234507475214635298947153003098169602 (-432042186111902177997/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_5_2 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 1648719965457449769184375969849732287477562975153545140922131907311945605946868162793546685570195180910093862433527066441873855283028615422943314968235900077920736293147566846528974597093793931154174216590091222678675484636934536218796489699574020 (-2193734447339133263163/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_5_3 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 1533854821363739461556979550505586815653074570149333726095309183260373663068237311235811766865263567680089427383913695393147861958790360259337929854627656363307577586208273179980820003925787135195169873333770870936945231844582466350431053564076162 (-432901544863939055079/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_5_4 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 2657681140379506296276255480417053155296976993464055014181341488675479281940839542904871495542684434165707810711753468314482630333246180770187847667964898032580857821348874872856122139262757789294141135885534128801939165906979539833958388715487494 (-54424049763909278253/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_5_5 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 1984757235636362056869139968245442662547243789109522623539928703799084342894471646995893400369439447336080830778599601297834153621081347931704214255045417998661539106461487320205952574180697433018317857451833929152879038103616035134109485767864449 (-21441568632286119/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_5_6 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 1655456874023826008661096902465094027372898863458296899286167263679371432867198924592427801195626158882888346470210419608846120896447820500055449324867875663835114466031849509072261172163075929967073369403995660466491072635329387185839101483684103 (-54820353526584649197/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_5_7 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 2221049865856060264082829329564133696861397727151964906261082964540520288280999052468429375852956124083553110767854922326852486866036582301684743420926702563187033145128016967926492692852325375742851013350320394982120233195884151964007342374092930 (-2151174613888234484493/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_5_8 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 1761071007640650638904875792580578884347692546889100988169478252192544573429135973114767543683033681545797632334877738787676980723303971121801800200459801696962940910810041365245549383771509039317908499936431010096683257647239883442110464487731330 (-546476003343601714689/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_5_9 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 2226655035254043127707817464969079644055548551531234656326447834381700152459075232712618467451423837726394777593327831976538955194915956852946976203101266511174163745184898050695223631642198715467095339491802099886651800263729232309212192721694850 (-2132030739711328830513/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_5 : ChartTree 46 8 :=
  .split 2 false
    (.split 0 true
      (.split 2 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p49_5_0)
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p49_5_1)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p49_5_2)))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p49_5_3))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p49_5_4)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p49_5_5)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p49_5_6))))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p49_5_7)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p49_5_8))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p49_5_9))

private theorem support_Hlawka330_advB2Span2Cap64p49_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_5_0.Valid model_Hlawka330_advB2Span2Cap64p49_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p49_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_5_1_valid : leaf_Hlawka330_advB2Span2Cap64p49_5_1.Valid model_Hlawka330_advB2Span2Cap64p49_5 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p49_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_5_2_valid : leaf_Hlawka330_advB2Span2Cap64p49_5_2.Valid model_Hlawka330_advB2Span2Cap64p49_5 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p49_5_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_5_3_valid : leaf_Hlawka330_advB2Span2Cap64p49_5_3.Valid model_Hlawka330_advB2Span2Cap64p49_5 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p49_5_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_5_4_valid : leaf_Hlawka330_advB2Span2Cap64p49_5_4.Valid model_Hlawka330_advB2Span2Cap64p49_5 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p49_5_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_5_5_valid : leaf_Hlawka330_advB2Span2Cap64p49_5_5.Valid model_Hlawka330_advB2Span2Cap64p49_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p49_5_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_5_6_valid : leaf_Hlawka330_advB2Span2Cap64p49_5_6.Valid model_Hlawka330_advB2Span2Cap64p49_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p49_5_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_5_7_valid : leaf_Hlawka330_advB2Span2Cap64p49_5_7.Valid model_Hlawka330_advB2Span2Cap64p49_5 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p49_5_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_5_8_valid : leaf_Hlawka330_advB2Span2Cap64p49_5_8.Valid model_Hlawka330_advB2Span2Cap64p49_5 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p49_5_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_5_9_valid : leaf_Hlawka330_advB2Span2Cap64p49_5_9.Valid model_Hlawka330_advB2Span2Cap64p49_5 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_5) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p49_5_9 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_5 : tree_Hlawka330_advB2Span2Cap64p49_5.Valid model_Hlawka330_advB2Span2Cap64p49_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p49_5_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p49_5_1_valid,leaf_Hlawka330_advB2Span2Cap64p49_5_2_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p49_5_3_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p49_5_4_valid,⟨leaf_Hlawka330_advB2Span2Cap64p49_5_5_valid,leaf_Hlawka330_advB2Span2Cap64p49_5_6_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p49_5_7_valid,leaf_Hlawka330_advB2Span2Cap64p49_5_8_valid⟩,leaf_Hlawka330_advB2Span2Cap64p49_5_9_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_5.orders model_Hlawka330_advB2Span2Cap64p49_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_5.orders model_Hlawka330_advB2Span2Cap64p49_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_5.orders model_Hlawka330_advB2Span2Cap64p49_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p49_5_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_5_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_2_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p49_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_5.signs i (model_Hlawka330_advB2Span2Cap64p49_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_5 valid_Hlawka330_advB2Span2Cap64p49_5
private def cap_Hlawka330_advB2Span2Cap64p49_6_8 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(27118007/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p49_6_8_valid : cap_Hlawka330_advB2Span2Cap64p49_6_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p49_6_8) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p49_6_9 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(24557683/50000000:ℚ),(6788577/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p49_6_9_valid : cap_Hlawka330_advB2Span2Cap64p49_6_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p49_6_9) (p:=(17/5:ℚ)) (caps:=![⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p49_6 : ChartReplay 128 61 10 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3814086781996723362172313963612433055824906195955498002293325174859586819642690425520381427760793401839702268640086043467257505341525584378532019405530842950363296220666268419376454626069859048114152484662621561757420930129475308462178465250182848883862404551918220107216717025768202730454102752749826217479444938570293185469676369118746532546383879140252430771424751401848236504560135191208813056176672596720094344940228842292813460711359192004536698894484112501179835897013199260941271023841880808886508656728158785519041673305635676789091871984583278561764884861109970659709037801664982482560358856930385863889380704429316339682856761628824251166157589816176972421662426923752697318194663577587291006704907156744113283575228838295633588913750668638170267819452371261795161336103122604127353405003639651527115445418968814073355292082949938926903480379225583490557528551143907676021946728844199355250711293551039050545762160090885783800769538506044609670036083283149785015732443833360748565121296714010144825117786144615473046003276168268651227666969132550692599362587118761173607741813244416270757649545108796263602619653242491523299087998293486599941835385072368233670591748781191195241736079334474917612191634810279550570656684677457708325763392313548654452206645002848773832272347718802992018392976179945766952502008565112501967423494949028076738892622656725755881360378093217813313511260656010569574269017575222807369017942366320408621762242136279753867480910083045802573833139953224000206696442263736404806361609485542512918060881269297449394214972644156803127014541631160 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p49_3_0,cap_Hlawka330_advB2Span2Cap64p49_3_5,cap_Hlawka330_advB2Span2Cap64p49_3_3,cap_Hlawka330_advB2Span2Cap64p49_3_4,cap_Hlawka330_advB2Span2Cap64p49_3_1,cap_Hlawka330_advB2Span2Cap64p49_3_2,cap_Hlawka330_advB2Span2Cap64p49_4_2,cap_Hlawka330_advB2Span2Cap64p49_5_6,cap_Hlawka330_advB2Span2Cap64p49_6_8,cap_Hlawka330_advB2Span2Cap64p49_6_9]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_6_0 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 2399071864011802771875424405144995789395282130635364216860288651641109119109136943932404373736539213831395875101360449059097326052304065483450123900143629487587827208163638026402169802292137679280662963514122211068915139253615531041347159730716801 (-677346847606413627/156250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_1 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 1974367088662572371907283878375280156190087205000993435055105237098050878330328687198250979006851693855358888044631469173554802171504537366376983493625673321198844523815977771742285122506149192434727383207912509277719285959895243736546734444572929 (-1097164245840384786759/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_2 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 2187485086814659966928004772180437106864997474003525256665882740507984765510549150843300254898039121127798646150839401575873022066137318015447035703037195132718899360286670316339262126851467480193663956682796559168814199347997546956360257911320833 (-2135975489353400459391/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_3 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 2530720478573865507801078438774102560034827857650504642124012455732317397731320588633345301045678352212719468002817348992723702785392736847728724842888688590132297232543911825045478726918140841817664161940367388181752893501693666035679765340364935 (-2182828871403252164937/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_4 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 2176210724661365723972341912114985898483064845284247838360697374826158430688033320676223772060794465025603387851662361606419901239253521285153666327514825848365669509610327789636737425912660108345731840015259920021698245718913602586726452563153025 (-549718092495864442071/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_5 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 2497136711319489480722627435066994119434280441264070008640981572325177008278315009063652166279527401564853242653405537165963781736955277723150726750116704610484751186276949938660453030436609283697848569470922722806342428661519448698794579981144324 (-2191165372025635524303/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_6 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 1464705063283226196452535386632684311202248290463057880567748337465593771898586380499336759368542529113773406737712572316854170269339288067820081631635486602960529006655408170464945083343296557464126613238377528152024279981843325505492993215140101 (-2192466158678882449383/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_7 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 1328688091812753964441935842603745656919817975560356637248069073547807343021985255134864538470066922035037568871587422933302506143556532173373247228252004212443722131879242880810235016911933383758134786060624832120412266835907073294285307009552901 (-1102701632853831038379/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_8 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 2249680444451787692710536573789112420435411428547409673687680611464685014886760018454783745287932924725100229125387894026514117603153791460981759830011268558899906853705465797567719245176034527678089913545193571011678187375550091050898201189482758 (-1088837778613529377479/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_9 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 1900652006778566064265533291965248102173675739260016231496545446818051860839124403607862518822233467354732089160262950816996330827522787924350508864240341034711369084018703209976381873548402035300368758603016769904593961900368303986150778185375877 (-2165773008845057373117/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_10 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 2152989807196695646527018562996702375030941993168194161317163806351355773646994150094664413424494022337064509082176385114689657212087607253277497671081700736489264510003097677595940093794562827498929335572722915542866058429747401485381020475658369 (-437393383624984285329/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_11 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 1213380748965031708673498577451787843110909676371326931880341389845193806625310523937686242071454473881099840061913882015845896481542831683920892617320483420955666014023739436630441888842651610739886701834773412881006240642974923212517190553862274 (-2206266024103018037697/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_12 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 1620502074442483475785668318666769607738984282346128108642143469551742591453283037554722215116933522145938223128612578597991229859816416788026377684167666958054515273430812837248294665231299096485264615312909094581328991708427863561494723260920071 (-1099878476551711082319/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_13 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 2435980548103567674808865664962631961928373467745632907972504457830236836517513317890016372522905226993626081438533563844045576386599657325669758481432195391160240344233050683259717108999828096615879136976753823117973548792948631355150052109324418 (-1074393295726652598717/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_14 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 1853749219304620097606656096797520608784788371468538416570767436019219013006391822485282578321641707894331680161819083076254537089643476072215956201052390234851312061475236516195141691008803180087309653424476395006585468895453966075825203280392322 (-1074439056183856197033/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_15 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 2014525283725386123187582270188778940453773795972785309111628244938053297555937509274548485875170095441046530400480341213421759869428001428102002260334578179678063168839603629620072726865023590552272686075295823255359941476398563184849037498970241 (-2190916653976864566477/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_16 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 1080235451679032189202326122393186866659238357596719142736512377102623235233507495967497034687772268156897850177093606908419735975102038836428434851090084114740251734931231436032351910020715720286918068090242162601082287870054977320842070180081794 (-548627917088986535973/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_17 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 1042053046595930335899401124212449722608696871729305372221031834203031193775167300487331622622931064301565668161611771957718592371152602907937917070697611515985139928054248019306002663231407641025536977337837444910315229425111642366685958137286916 (-550591283816227680579/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_6_18 : ReplayLeaf 61 10 := (decodeReplayLeaf 16 861253247396404005573485801517386950427473719947579619478628689953422505513415694715008997739076274462235813740186305333740806968070426500813168054066515687873156173350417471764725218448702964175639412461282495808467948130082576125266661961031809 (-34430292944387751483/7812500000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_6 : ChartTree 61 10 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_0)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_1)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_2)))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_3)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_4)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_5)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_6)))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_7))))
    (.split 2 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_8)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_9)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_10)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_11))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_12))))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_13)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_14)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_15)
              (.split 1 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_16)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_17)))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p49_6_18)))))

private theorem support_Hlawka330_advB2Span2Cap64p49_6 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_6.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_0.Valid model_Hlawka330_advB2Span2Cap64p49_6 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p49_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_1_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_1.Valid model_Hlawka330_advB2Span2Cap64p49_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p49_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_2_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_2.Valid model_Hlawka330_advB2Span2Cap64p49_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p49_6_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_3_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_3.Valid model_Hlawka330_advB2Span2Cap64p49_6 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p49_6_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_4_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_4.Valid model_Hlawka330_advB2Span2Cap64p49_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p49_6_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_5_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_5.Valid model_Hlawka330_advB2Span2Cap64p49_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p49_6_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_6_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_6.Valid model_Hlawka330_advB2Span2Cap64p49_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p49_6_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_7_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_7.Valid model_Hlawka330_advB2Span2Cap64p49_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p49_6_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_8_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_8.Valid model_Hlawka330_advB2Span2Cap64p49_6 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p49_6_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_9_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_9.Valid model_Hlawka330_advB2Span2Cap64p49_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p49_6_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_10_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_10.Valid model_Hlawka330_advB2Span2Cap64p49_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p49_6_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_11_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_11.Valid model_Hlawka330_advB2Span2Cap64p49_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p49_6_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_12_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_12.Valid model_Hlawka330_advB2Span2Cap64p49_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p49_6_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_13_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_13.Valid model_Hlawka330_advB2Span2Cap64p49_6 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p49_6_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_14_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_14.Valid model_Hlawka330_advB2Span2Cap64p49_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p49_6_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_15_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_15.Valid model_Hlawka330_advB2Span2Cap64p49_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p49_6_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_16_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_16.Valid model_Hlawka330_advB2Span2Cap64p49_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p49_6_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_17_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_17.Valid model_Hlawka330_advB2Span2Cap64p49_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p49_6_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_6_18_valid : leaf_Hlawka330_advB2Span2Cap64p49_6_18.Valid model_Hlawka330_advB2Span2Cap64p49_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p49_6_18 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_6 : tree_Hlawka330_advB2Span2Cap64p49_6.Valid model_Hlawka330_advB2Span2Cap64p49_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p49_6_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p49_6_1_valid,leaf_Hlawka330_advB2Span2Cap64p49_6_2_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p49_6_3_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p49_6_4_valid,⟨leaf_Hlawka330_advB2Span2Cap64p49_6_5_valid,leaf_Hlawka330_advB2Span2Cap64p49_6_6_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p49_6_7_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p49_6_8_valid,⟨leaf_Hlawka330_advB2Span2Cap64p49_6_9_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p49_6_10_valid,leaf_Hlawka330_advB2Span2Cap64p49_6_11_valid⟩,leaf_Hlawka330_advB2Span2Cap64p49_6_12_valid⟩⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p49_6_13_valid,⟨leaf_Hlawka330_advB2Span2Cap64p49_6_14_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p49_6_15_valid,⟨leaf_Hlawka330_advB2Span2Cap64p49_6_16_valid,leaf_Hlawka330_advB2Span2Cap64p49_6_17_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p49_6_18_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_6 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_6.orders model_Hlawka330_advB2Span2Cap64p49_6.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_6.orders model_Hlawka330_advB2Span2Cap64p49_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_6.orders model_Hlawka330_advB2Span2Cap64p49_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_6.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_4_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_5_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_6_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_6_9_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p49_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_6.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_6.signs i (model_Hlawka330_advB2Span2Cap64p49_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_6 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_6 valid_Hlawka330_advB2Span2Cap64p49_6

private def model_Hlawka330_advB2Span2Cap64p49_7 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3307817021972372564219090761474201651691086998648796 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_7_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 769587055692021730279822340351172775405990817868533997455127860796843820893540082263092667656423208675794887270901076080521389859090214192419310500881273822928030986298969316077282715530936628047040604658698957880451249586480406562 (-997980910093179368547/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_7 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_7_0

private theorem support_Hlawka330_advB2Span2Cap64p49_7 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_7.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_7_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_7_0.Valid model_Hlawka330_advB2Span2Cap64p49_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_7 : tree_Hlawka330_advB2Span2Cap64p49_7.Valid model_Hlawka330_advB2Span2Cap64p49_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_7 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_7.orders model_Hlawka330_advB2Span2Cap64p49_7.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_7.orders model_Hlawka330_advB2Span2Cap64p49_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_7.orders model_Hlawka330_advB2Span2Cap64p49_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_7.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_7.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_7.signs i (model_Hlawka330_advB2Span2Cap64p49_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_7 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_7 valid_Hlawka330_advB2Span2Cap64p49_7

private def model_Hlawka330_advB2Span2Cap64p49_8 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3307817021972372564219090761474201651691086998648796 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_8_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 769587055692021730279822340351172775405990817868533997455127860796843820893540082263092667656423208675794887270901076080521389073425789458422583604618754969731433809776193191114658111146625615293296119110620485997460276026397171746 (-19959618029633427/5000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_8 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_8_0

private theorem support_Hlawka330_advB2Span2Cap64p49_8 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_8.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_8_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_8_0.Valid model_Hlawka330_advB2Span2Cap64p49_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_8) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_8_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_8 : tree_Hlawka330_advB2Span2Cap64p49_8.Valid model_Hlawka330_advB2Span2Cap64p49_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_8_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_8 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_8.orders model_Hlawka330_advB2Span2Cap64p49_8.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_8.orders model_Hlawka330_advB2Span2Cap64p49_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_8.orders model_Hlawka330_advB2Span2Cap64p49_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_8.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_8.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_8.signs i (model_Hlawka330_advB2Span2Cap64p49_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_8 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_8 valid_Hlawka330_advB2Span2Cap64p49_8

private def model_Hlawka330_advB2Span2Cap64p49_9 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2782652401561943770587740875165902312517915216846148 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_9_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 768034603856420167929641587997546442253381820683248295965479987099420467847686824130525444260411202130046714704039027833036411955453265883439121240100365576452525758884240937530147930321139798813040216962323709606667831401585803298 (-248991934189457861157/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_9 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_9_0

private theorem support_Hlawka330_advB2Span2Cap64p49_9 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_9.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_9_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_9_0.Valid model_Hlawka330_advB2Span2Cap64p49_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_9) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_9_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_9 : tree_Hlawka330_advB2Span2Cap64p49_9.Valid model_Hlawka330_advB2Span2Cap64p49_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_9_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_9 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_9.orders model_Hlawka330_advB2Span2Cap64p49_9.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_9.orders model_Hlawka330_advB2Span2Cap64p49_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_9.orders model_Hlawka330_advB2Span2Cap64p49_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_9.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_9.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_9.signs i (model_Hlawka330_advB2Span2Cap64p49_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_9 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_9 valid_Hlawka330_advB2Span2Cap64p49_9

private def model_Hlawka330_advB2Span2Cap64p49_10 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2604094236767535341205772311413319647253659248884712 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_10_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 765492598733050424512889948093884139507181032440107382876966480730009687664731932304536924507598951547073840396391932090581015456422153410180740226070065091699470109606414552796138603759348839143244698419382596096616465607881093154 (-1985342668861106143563/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_10 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_10_0

private theorem support_Hlawka330_advB2Span2Cap64p49_10 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_10.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_10_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_10_0.Valid model_Hlawka330_advB2Span2Cap64p49_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_10) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_10_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_10 : tree_Hlawka330_advB2Span2Cap64p49_10.Valid model_Hlawka330_advB2Span2Cap64p49_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_10_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_10 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_10.orders model_Hlawka330_advB2Span2Cap64p49_10.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_10.orders model_Hlawka330_advB2Span2Cap64p49_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_10.orders model_Hlawka330_advB2Span2Cap64p49_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_10.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_10.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_10.signs i (model_Hlawka330_advB2Span2Cap64p49_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_10 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_10 valid_Hlawka330_advB2Span2Cap64p49_10

private def model_Hlawka330_advB2Span2Cap64p49_11 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1990114806548773046569759893247459712538477912504916259186110852967898908729054870704829268809275906225 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_11_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2676224810376550710206049415215145141440603038324753346690802993104976958753839144595453403191969895707689116891109812371979073198736734043283901819595109368800728749261365397801845825354358359712957592211263949452260970033922960989634236639920128 (-273902977203821436081/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_11 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_11_0

private theorem support_Hlawka330_advB2Span2Cap64p49_11 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_11.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_11_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_11_0.Valid model_Hlawka330_advB2Span2Cap64p49_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_11) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_11_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_11 : tree_Hlawka330_advB2Span2Cap64p49_11.Valid model_Hlawka330_advB2Span2Cap64p49_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_11_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_11 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_11.orders model_Hlawka330_advB2Span2Cap64p49_11.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_11.orders model_Hlawka330_advB2Span2Cap64p49_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_11.orders model_Hlawka330_advB2Span2Cap64p49_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_11.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_11.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_11.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_11.signs i (model_Hlawka330_advB2Span2Cap64p49_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_11 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_11 valid_Hlawka330_advB2Span2Cap64p49_11

private def model_Hlawka330_advB2Span2Cap64p49_12 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3563556440944858167137502133464008256275915971224528 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_12_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 789180189968943485746101276997554984580479450828246484921326540600026154186821361981481325963465478078114522574179676307043047729080747468759022873377741796958972255770864698470618041937830027584697911813347021378413094540989603883 (-102338879125775973/25000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_12 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_12_0

private theorem support_Hlawka330_advB2Span2Cap64p49_12 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_12.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_12_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_12_0.Valid model_Hlawka330_advB2Span2Cap64p49_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_12) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_12_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_12 : tree_Hlawka330_advB2Span2Cap64p49_12.Valid model_Hlawka330_advB2Span2Cap64p49_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_12_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_12 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_12.orders model_Hlawka330_advB2Span2Cap64p49_12.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_12.orders model_Hlawka330_advB2Span2Cap64p49_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_12.orders model_Hlawka330_advB2Span2Cap64p49_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_12.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_12.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_12.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_12.signs i (model_Hlawka330_advB2Span2Cap64p49_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_12 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_12 valid_Hlawka330_advB2Span2Cap64p49_12

private def model_Hlawka330_advB2Span2Cap64p49_13 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 905564522556740835801359816764899188795961087050125 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_13_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3441302107163320155161968503266481584441101636996610248024940987091883130173655143799434492188019378750489603232479423267433138295875742490026116623594894716315236590526225012638977644510306161387456631876683906920715972783186001214033391930114082 (-39635789067527037/10000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_13 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_13_0

private theorem support_Hlawka330_advB2Span2Cap64p49_13 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_13.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_13_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_13_0.Valid model_Hlawka330_advB2Span2Cap64p49_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_13) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_13_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_13 : tree_Hlawka330_advB2Span2Cap64p49_13.Valid model_Hlawka330_advB2Span2Cap64p49_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_13_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_13 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_13.orders model_Hlawka330_advB2Span2Cap64p49_13.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_13.orders model_Hlawka330_advB2Span2Cap64p49_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_13.orders model_Hlawka330_advB2Span2Cap64p49_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_13.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_13.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_13.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_13.signs i (model_Hlawka330_advB2Span2Cap64p49_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_13 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_13 valid_Hlawka330_advB2Span2Cap64p49_13

private def model_Hlawka330_advB2Span2Cap64p49_14 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 905564522556740835801359816764899188795961087050125 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_14_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3452328528576822489478141059433181629528606257244071354620349478123625984747797329603812865663205311278841380641347070534553092840455711639967148108206696575383694104971272503479445895633789644158680619356699017170142134354310023189023341305913378 (-99406969840011897/25000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_14 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_14_0

private theorem support_Hlawka330_advB2Span2Cap64p49_14 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_14.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_14_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_14_0.Valid model_Hlawka330_advB2Span2Cap64p49_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_14) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_14_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_14 : tree_Hlawka330_advB2Span2Cap64p49_14.Valid model_Hlawka330_advB2Span2Cap64p49_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_14_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_14 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_14.orders model_Hlawka330_advB2Span2Cap64p49_14.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_14.orders model_Hlawka330_advB2Span2Cap64p49_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_14.orders model_Hlawka330_advB2Span2Cap64p49_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_14.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_14.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_14.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_14.signs i (model_Hlawka330_advB2Span2Cap64p49_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_14 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_14 valid_Hlawka330_advB2Span2Cap64p49_14

private def model_Hlawka330_advB2Span2Cap64p49_15 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3517520727275816221064706842091839194331713589649812 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_15_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3487385171659855110201512453302096560640367210619563182669401372581365021114189932730915254091399191519135066065378997455783944996380467319447372019343430956865029276249392650260118007776612657395357995575328573892754558410592500382186697356152883 (-2705439440474427/625000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_15 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_15_0

private theorem support_Hlawka330_advB2Span2Cap64p49_15 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_15.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_15_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_15_0.Valid model_Hlawka330_advB2Span2Cap64p49_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_15) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_15_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_15 : tree_Hlawka330_advB2Span2Cap64p49_15.Valid model_Hlawka330_advB2Span2Cap64p49_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_15_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_15 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_15.orders model_Hlawka330_advB2Span2Cap64p49_15.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_15.orders model_Hlawka330_advB2Span2Cap64p49_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_15.orders model_Hlawka330_advB2Span2Cap64p49_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_15.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_15.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_15.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_15.signs i (model_Hlawka330_advB2Span2Cap64p49_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_15 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_15 valid_Hlawka330_advB2Span2Cap64p49_15

private def model_Hlawka330_advB2Span2Cap64p49_16 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3517520727275816221064706842091839194331713589649812 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_16_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3430539384883093394674778608948889570189946588956729714881860270427697886100787031028697086446531337400889754787244696642955097284183832421276262970270538696404537156548092392573560037555495974932921655056956133914911648134359629645125330147188770 (-10726097442812983173/2500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_16 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_16_0

private theorem support_Hlawka330_advB2Span2Cap64p49_16 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_16.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_16_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_16_0.Valid model_Hlawka330_advB2Span2Cap64p49_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_16) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_16_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_16 : tree_Hlawka330_advB2Span2Cap64p49_16.Valid model_Hlawka330_advB2Span2Cap64p49_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_16_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_16 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_16.orders model_Hlawka330_advB2Span2Cap64p49_16.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_16.orders model_Hlawka330_advB2Span2Cap64p49_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_16.orders model_Hlawka330_advB2Span2Cap64p49_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_16.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_16.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_16.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_16.signs i (model_Hlawka330_advB2Span2Cap64p49_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_16 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_16 valid_Hlawka330_advB2Span2Cap64p49_16
private def model_Hlawka330_advB2Span2Cap64p49_17 : ChartReplay 128 11 3 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 368303397763908683986571317988408191586259217621113564801744878546536573569060955962815673295361700228277565968922926155491183927688419267712512344852288926835226138471625093042223358510650688968888147508028477713435523640125306427698557078180006026997402510697876762070244463752985948 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p49_4_2,cap_Hlawka330_advB2Span2Cap64p49_3_0,cap_Hlawka330_advB2Span2Cap64p49_3_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_17_0 : ReplayLeaf 11 3 := (decodeReplayLeaf 16 2974144297909111671739602485373768886466118923961164386429456612432298033930051333278552284720913604508516467709842712740569501307132576801292727778447042568138665826647504166326210733273282530729462464318661557702728087438599595032846053432094849 (-2692039620588023277/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p49_17_1 : ReplayLeaf 11 3 := (decodeReplayLeaf 16 2389485811856596034472913677839177384340302232189529639921660052071561225536113188238147673834812783177673399034985984588852101110102208511520244911914676959339783551960376809870819828607985434912079108382272713960382635879537101613509308276695169 (-27594554865852387/6250000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_17 : ChartTree 11 3 :=
  .split 2 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p49_17_0)
    (.leaf leaf_Hlawka330_advB2Span2Cap64p49_17_1)

private theorem support_Hlawka330_advB2Span2Cap64p49_17 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_17.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_17_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_17_0.Valid model_Hlawka330_advB2Span2Cap64p49_17 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_17) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p49_17_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p49_17_1_valid : leaf_Hlawka330_advB2Span2Cap64p49_17_1.Valid model_Hlawka330_advB2Span2Cap64p49_17 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_17) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p49_17_1 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_17 : tree_Hlawka330_advB2Span2Cap64p49_17.Valid model_Hlawka330_advB2Span2Cap64p49_17 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p49_17_0_valid,leaf_Hlawka330_advB2Span2Cap64p49_17_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_17 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_17.orders model_Hlawka330_advB2Span2Cap64p49_17.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_17.orders model_Hlawka330_advB2Span2Cap64p49_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_17.orders model_Hlawka330_advB2Span2Cap64p49_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_17.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p49_4_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p49_3_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p49_17.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_17.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_17.signs i (model_Hlawka330_advB2Span2Cap64p49_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_17 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_17 valid_Hlawka330_advB2Span2Cap64p49_17

private def model_Hlawka330_advB2Span2Cap64p49_18 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 175204799074349348629481728734763096114915306955247861677685154885204325707968 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_18_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 15 666229126566105619657798802890950911554005466385181613656422156850653720568618731065994760380272132675059401868996936259866998250376133339169600054249286192382572115097778666757312446540820330886051924490032513053677284061315457024 (-429156904376966079873/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_18 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_18_0

private theorem support_Hlawka330_advB2Span2Cap64p49_18 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_18.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_18_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_18_0.Valid model_Hlawka330_advB2Span2Cap64p49_18 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_18) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_18_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_18 : tree_Hlawka330_advB2Span2Cap64p49_18.Valid model_Hlawka330_advB2Span2Cap64p49_18 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_18_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_18 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_18.orders model_Hlawka330_advB2Span2Cap64p49_18.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_18.orders model_Hlawka330_advB2Span2Cap64p49_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_18.orders model_Hlawka330_advB2Span2Cap64p49_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_18.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_18.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_18.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_18.signs i (model_Hlawka330_advB2Span2Cap64p49_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_18 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_18 valid_Hlawka330_advB2Span2Cap64p49_18

private def model_Hlawka330_advB2Span2Cap64p49_19 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3451428295599536943458277078747835896478634263580067 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_19_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2723885563553610092739238875368014395300742283175015964653968614761365856866517371743980646675395619134171031162890059155079419862429276811155541183825345087470348327724787318401307161418606755176059529917332782029519060490598582282424453370290176 (-2179054202802641880291/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_19 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_19_0

private theorem support_Hlawka330_advB2Span2Cap64p49_19 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_19.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_19_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_19_0.Valid model_Hlawka330_advB2Span2Cap64p49_19 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_19) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_19_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_19 : tree_Hlawka330_advB2Span2Cap64p49_19.Valid model_Hlawka330_advB2Span2Cap64p49_19 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_19_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_19 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_19.orders model_Hlawka330_advB2Span2Cap64p49_19.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_19.orders model_Hlawka330_advB2Span2Cap64p49_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_19.orders model_Hlawka330_advB2Span2Cap64p49_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_19.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_19.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_19.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_19.signs i (model_Hlawka330_advB2Span2Cap64p49_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_19 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_19 valid_Hlawka330_advB2Span2Cap64p49_19

private def model_Hlawka330_advB2Span2Cap64p49_20 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 43373655391231105843640977 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_20_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 788218120256126713742855909647731876146722392787261919507287867013827158479053067292013870407742136217034005386565980264041223842041659563496225147008273845948712509951378778305844371767131977285172895334659360627945510262874169378 (-63883825149170995131/15625000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_20 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_20_0

private theorem support_Hlawka330_advB2Span2Cap64p49_20 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_20.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_20_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_20_0.Valid model_Hlawka330_advB2Span2Cap64p49_20 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_20) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_20_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_20 : tree_Hlawka330_advB2Span2Cap64p49_20.Valid model_Hlawka330_advB2Span2Cap64p49_20 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_20_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_20 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_20.orders model_Hlawka330_advB2Span2Cap64p49_20.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_20.orders model_Hlawka330_advB2Span2Cap64p49_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_20.orders model_Hlawka330_advB2Span2Cap64p49_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_20.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_20.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_20.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_20.signs i (model_Hlawka330_advB2Span2Cap64p49_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_20 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_20 valid_Hlawka330_advB2Span2Cap64p49_20

private def model_Hlawka330_advB2Span2Cap64p49_21 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3571492116280126489962890441498661520066512496287208 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_21_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 168905479607152711209444673389189803516478576411948849333298031465659513546465873790809364070355396226655575327261570699342933222073094307925619795830958633817702059505040312466565569877840548060559490073299828846635 (-3945735642042177/1000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_21 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_21_0

private theorem support_Hlawka330_advB2Span2Cap64p49_21 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_21.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_21_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_21_0.Valid model_Hlawka330_advB2Span2Cap64p49_21 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_21) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_21_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_21 : tree_Hlawka330_advB2Span2Cap64p49_21.Valid model_Hlawka330_advB2Span2Cap64p49_21 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_21_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_21 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_21.orders model_Hlawka330_advB2Span2Cap64p49_21.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_21.orders model_Hlawka330_advB2Span2Cap64p49_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_21.orders model_Hlawka330_advB2Span2Cap64p49_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_21.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_21.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_21.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_21.signs i (model_Hlawka330_advB2Span2Cap64p49_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_21 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_21 valid_Hlawka330_advB2Span2Cap64p49_21

private def model_Hlawka330_advB2Span2Cap64p49_22 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 70064661289333648898185302919544583103069138663737875002223893308415105945272 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_22_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3345076407633333209146860554141266956768475289307647444901460475946197557067173402408680318604030211093012813541566249814572884615639427665252239572995484899920815624280527884574924578226473441051620256549675835439974491408927660393785563819753506 (-50570030373108482319/12500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_22 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_22_0

private theorem support_Hlawka330_advB2Span2Cap64p49_22 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_22.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_22_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_22_0.Valid model_Hlawka330_advB2Span2Cap64p49_22 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_22) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_22_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_22 : tree_Hlawka330_advB2Span2Cap64p49_22.Valid model_Hlawka330_advB2Span2Cap64p49_22 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_22_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_22 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_22.orders model_Hlawka330_advB2Span2Cap64p49_22.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_22.orders model_Hlawka330_advB2Span2Cap64p49_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_22.orders model_Hlawka330_advB2Span2Cap64p49_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_22.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_22.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_22.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_22.signs i (model_Hlawka330_advB2Span2Cap64p49_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_22 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_22 valid_Hlawka330_advB2Span2Cap64p49_22

private def model_Hlawka330_advB2Span2Cap64p49_23 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 24712265498477112072192483366140268538612431801892325129458684076930983598605629229402468305193930244435 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p49_23_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2758431790969349386185880295735162295244699817917194458526134385733199176436140597835640043123094117438352650653890770511890608602253560198328370312372962903575024105448548166626469646588729783384460061002267346954837462103760586384150245747929122 (-1080420830428850318541/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p49_23 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p49_23_0

private theorem support_Hlawka330_advB2Span2Cap64p49_23 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p49_23.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p49_23_0_valid : leaf_Hlawka330_advB2Span2Cap64p49_23_0.Valid model_Hlawka330_advB2Span2Cap64p49_23 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p49_23) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p49_23_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p49_23 : tree_Hlawka330_advB2Span2Cap64p49_23.Valid model_Hlawka330_advB2Span2Cap64p49_23 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p49_23_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_23 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p49_23.orders model_Hlawka330_advB2Span2Cap64p49_23.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p49_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p49_23.orders model_Hlawka330_advB2Span2Cap64p49_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p49_23.orders model_Hlawka330_advB2Span2Cap64p49_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p49_23.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p49_23.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p49_23.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p49_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p49_23.signs i (model_Hlawka330_advB2Span2Cap64p49_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p49_23 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p49_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p49_23 valid_Hlawka330_advB2Span2Cap64p49_23
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 24) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 24 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]]]
    let S : Fin 24 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![true,true,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_10 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_11 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_12 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_13 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_14 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_15 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_16 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_17 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_18 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_19 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_20 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_21 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_22 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p49_23 p ha hb X h

#print axioms solution
