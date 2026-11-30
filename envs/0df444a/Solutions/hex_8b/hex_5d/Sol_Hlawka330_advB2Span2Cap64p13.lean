-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:19:10.974494+00:00
-- url     : https://prove2.me/submissions/0e64694e-0cdb-4629-8d14-d874dd8adb7f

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

private def model_Hlawka330_advB2Span2Cap64p13_0 : ChartReplay 128 8 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 526369763293882880184771988813247350813407291500643094890770435886526046641116745281809587198229890393172760704960833185311705503463762715348337152223016843084116024080783980513390683997526556144806144424332 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p13_0_0 : ReplayLeaf 8 0 := (decodeReplayLeaf 16 1015862284062421761232831988225904416680619989415832615691790100046734495526326596380506719623534667025836219202222040031745289310846791943852927924276119189710874116069614556565696003685858232445270337170682609937864360719108307348648902149988352 (-110082440874373917/25000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p13_0 : ChartTree 8 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p13_0_0

private theorem support_Hlawka330_advB2Span2Cap64p13_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p13_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p13_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p13_0_0.Valid model_Hlawka330_advB2Span2Cap64p13_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_0) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p13_0_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p13_0 : tree_Hlawka330_advB2Span2Cap64p13_0.Valid model_Hlawka330_advB2Span2Cap64p13_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p13_0_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p13_0.orders model_Hlawka330_advB2Span2Cap64p13_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p13_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p13_0.orders model_Hlawka330_advB2Span2Cap64p13_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p13_0.orders model_Hlawka330_advB2Span2Cap64p13_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p13_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p13_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p13_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p13_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p13_0.signs i (model_Hlawka330_advB2Span2Cap64p13_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p13_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p13_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p13_0 valid_Hlawka330_advB2Span2Cap64p13_0

private def model_Hlawka330_advB2Span2Cap64p13_1 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 172522110467718770459249812659874720058016860192242585749109661893997504707928 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p13_1_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 1495664888717470837921392811738415344722820056253558191641765458182294258337586109994479372070469641292355212507209960369586872232544396348892816928521989840079545353749926425420310309551171488479329141062768193454218629598567253523814584329383936 (-2094544676349117905811/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p13_1 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p13_1_0

private theorem support_Hlawka330_advB2Span2Cap64p13_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p13_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p13_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p13_1_0.Valid model_Hlawka330_advB2Span2Cap64p13_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p13_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p13_1 : tree_Hlawka330_advB2Span2Cap64p13_1.Valid model_Hlawka330_advB2Span2Cap64p13_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p13_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p13_1.orders model_Hlawka330_advB2Span2Cap64p13_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p13_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p13_1.orders model_Hlawka330_advB2Span2Cap64p13_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p13_1.orders model_Hlawka330_advB2Span2Cap64p13_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p13_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p13_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p13_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p13_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p13_1.signs i (model_Hlawka330_advB2Span2Cap64p13_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p13_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p13_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p13_1 valid_Hlawka330_advB2Span2Cap64p13_1

private def model_Hlawka330_advB2Span2Cap64p13_2 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2230048329782298326484854299059327172118575348658077 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p13_2_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 534175783001566169779634065971078942034008156519711398057601830289022032438643606869525880175719400345317682424032738687513585530517333446659597144408245994799007274477807633660870046857846618243152483280457390240857311592384786175052324704063488 (-2145288696831241633887/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p13_2 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p13_2_0

private theorem support_Hlawka330_advB2Span2Cap64p13_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p13_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p13_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p13_2_0.Valid model_Hlawka330_advB2Span2Cap64p13_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p13_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p13_2 : tree_Hlawka330_advB2Span2Cap64p13_2.Valid model_Hlawka330_advB2Span2Cap64p13_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p13_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p13_2.orders model_Hlawka330_advB2Span2Cap64p13_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p13_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p13_2.orders model_Hlawka330_advB2Span2Cap64p13_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p13_2.orders model_Hlawka330_advB2Span2Cap64p13_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p13_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p13_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p13_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p13_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p13_2.signs i (model_Hlawka330_advB2Span2Cap64p13_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p13_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p13_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p13_2 valid_Hlawka330_advB2Span2Cap64p13_2
private def cap_Hlawka330_advB2Span2Cap64p13_3_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p13_3_0_valid : cap_Hlawka330_advB2Span2Cap64p13_3_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p13_3_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p13_3_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p13_3_1_valid : cap_Hlawka330_advB2Span2Cap64p13_3_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p13_3_1) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p13_3_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p13_3_2_valid : cap_Hlawka330_advB2Span2Cap64p13_3_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p13_3_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p13_3_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p13_3_3_valid : cap_Hlawka330_advB2Span2Cap64p13_3_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p13_3_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p13_3_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p13_3_4_valid : cap_Hlawka330_advB2Span2Cap64p13_3_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p13_3_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p13_3_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p13_3_5_valid : cap_Hlawka330_advB2Span2Cap64p13_3_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p13_3_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p13_3_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p13_3_6_valid : cap_Hlawka330_advB2Span2Cap64p13_3_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p13_3_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p13_3_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p13_3_7_valid : cap_Hlawka330_advB2Span2Cap64p13_3_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p13_3_7) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p13_3 : ChartReplay 128 62 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 458515279607427861614934634155673831308647866767274429574371745315283587216546154891859998035694225991995052883342406142007638630064916130374863357623188506327541855587266574625853713311053015140301755976542275876581098305496988420247124774695291099459324267440405940189263449747433579406491084208125213514840869013365299709993490943166403442150841072920121745306066321171055305957115696723988104783126023573541240920360434866784892686499707714832364350800294231206559215177551588362062751251362432302019542111657446816838751478902300644693448452980223136869001311296638637115705736596280556556273858600573736826074369349593657409907277292360717347029755061780852223846250012148197084886460127165844662634389384257272143865381980914620922777270472347006142947566112684322012161211498833074853653742374137483633265652306874968557659531481476306749323004283835939915772733675633489826247860712917252075262454954298570528185343364005833608324310147792286310309342336262878430374370746794927325580293888471146400995043589095272529857522932486431744903949657617923715618374888515642694378699198275971835286915817582538178254606142602053304393408122061564966756208033184351727291534436275664816716843266239855133529090670173155009594104731620279443717411085457984505402724228024446589760023098556871621703189553172043774197795350559484433436333134260724022054862637327272089818757035801955123335335587248572127842366101042422163027729608120472378366947727686488660344467652364336004849763678912371610641374583706273245858683059666199661199661653589244124594552592115922805140352901937643583663206948021866485802 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p13_3_0,cap_Hlawka330_advB2Span2Cap64p13_3_1,cap_Hlawka330_advB2Span2Cap64p13_3_2,cap_Hlawka330_advB2Span2Cap64p13_3_3,cap_Hlawka330_advB2Span2Cap64p13_3_4,cap_Hlawka330_advB2Span2Cap64p13_3_5,cap_Hlawka330_advB2Span2Cap64p13_3_6,cap_Hlawka330_advB2Span2Cap64p13_3_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p13_3_0 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 313801135814377424706772903249475697561012866159748276004182249469639401634002032715897548289317435645707474001367006338191683332713115156091164957302990155394394285180501721130763448430412322600270011351090560352924842260370070091262148398743808 (-2684088227213127531/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_3_1 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 714218371858989983329779587172625469397891336505375669032470257731947037219710099556244187355494922207381001955914328545938416352118379929180292150027330431231405885475579499709029280011086866333854942002573210149227683824028584803860039392395520 (-548833270731724692357/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_3_2 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 1161424570287424413749082962835673344425069832682105046265161802581055745234630561770958715489821873831731033946870046087148638774910625293702039393507053547359285280018213313946499989542388016392975338760861634487243080260355010228469423069171841 (-2173784139237352055571/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_3_3 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 2745089588980853172948938714047942255590888436255427515677445552758442233250883207976108956815212248636071992387964969974172759439857788116932150308385600273910255502657455450127857938767073959475147284810672539194573674826253596781569136796950788 (-107980947326429580993/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_3_4 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 1580582651599616023090427858649916496120798465659671370686743212169112852499363922248388822987718991036401578624360016669305428146107390564743605892337944930853638297279079770867440149533609723236858606455677671086694149802132621663254993771626756 (-5399129179901634063/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_3_5 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 1645039716382196614345797876619444874380055882717094077954810130446166511344873473106113693342147679098542889200755664720953453360442209234068479076609404682308542435080574182225173098084125178625731475784258342019966341574968505224306846026105092 (-2193416108085175575591/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_3_6 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 1242195661694123466909028845094420155843598882366038589900701456623446346126407273707852249148352588384258980793800118190273358128253215214192419390153058934288984247744410699099233733789900258206136870731574981903393269055897463534595253346627717 (-135947087866011347001/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_3_7 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3109681745372906261380594818163351529505177802262057629939011582912030238817694400639730576101747068556461781375120219858003590337203531459279089884683735483076433898603521205790544174605192703159233176349838221847931862201718254468629854601580674 (-216421343480964771/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_3_8 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 2090338732448170305049837743620498636889450473994518602994322927332443455332323130912674404781761210355825621492359084193163198982662040738647198264284051542364933767904282017490158280550628083313970086339993069844964923343398891322544684806619655 (-4270076315897173383/1000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_3_9 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 2088335853659825130800172161082054020273785379406865335127460642661464906208029851484832534418085686029943675643404599319933488664127683760610404729027679678114358351739184438703388563489005023930248141483888262962689577544639523708449293134660103 (-2121146495520129/500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_3_10 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 1034540564600830266863825267768885674864306532437169683642837837005879296372233602792853685180183799862777898098726516378209166555964003590850743233140410758593841012364193804265737418753019686934802923932538075832800305259193733197333408205177351 (-10626925014274481901/2500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p13_3 : ChartTree 62 8 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_3_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_3_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p13_3_2))
      (.split 2 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_3_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_3_4))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p13_3_5)))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p13_3_6)
      (.split 2 true
        (.split 2 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_3_7)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_3_8))
        (.split 2 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_3_9)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_3_10))))

private theorem support_Hlawka330_advB2Span2Cap64p13_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p13_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p13_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p13_3_0.Valid model_Hlawka330_advB2Span2Cap64p13_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p13_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_3_1_valid : leaf_Hlawka330_advB2Span2Cap64p13_3_1.Valid model_Hlawka330_advB2Span2Cap64p13_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p13_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_3_2_valid : leaf_Hlawka330_advB2Span2Cap64p13_3_2.Valid model_Hlawka330_advB2Span2Cap64p13_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p13_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_3_3_valid : leaf_Hlawka330_advB2Span2Cap64p13_3_3.Valid model_Hlawka330_advB2Span2Cap64p13_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p13_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_3_4_valid : leaf_Hlawka330_advB2Span2Cap64p13_3_4.Valid model_Hlawka330_advB2Span2Cap64p13_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p13_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_3_5_valid : leaf_Hlawka330_advB2Span2Cap64p13_3_5.Valid model_Hlawka330_advB2Span2Cap64p13_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p13_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_3_6_valid : leaf_Hlawka330_advB2Span2Cap64p13_3_6.Valid model_Hlawka330_advB2Span2Cap64p13_3 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p13_3_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_3_7_valid : leaf_Hlawka330_advB2Span2Cap64p13_3_7.Valid model_Hlawka330_advB2Span2Cap64p13_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p13_3_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_3_8_valid : leaf_Hlawka330_advB2Span2Cap64p13_3_8.Valid model_Hlawka330_advB2Span2Cap64p13_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p13_3_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_3_9_valid : leaf_Hlawka330_advB2Span2Cap64p13_3_9.Valid model_Hlawka330_advB2Span2Cap64p13_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p13_3_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_3_10_valid : leaf_Hlawka330_advB2Span2Cap64p13_3_10.Valid model_Hlawka330_advB2Span2Cap64p13_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p13_3_10 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p13_3 : tree_Hlawka330_advB2Span2Cap64p13_3.Valid model_Hlawka330_advB2Span2Cap64p13_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p13_3_0_valid,leaf_Hlawka330_advB2Span2Cap64p13_3_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p13_3_2_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p13_3_3_valid,leaf_Hlawka330_advB2Span2Cap64p13_3_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p13_3_5_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p13_3_6_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p13_3_7_valid,leaf_Hlawka330_advB2Span2Cap64p13_3_8_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p13_3_9_valid,leaf_Hlawka330_advB2Span2Cap64p13_3_10_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p13_3.orders model_Hlawka330_advB2Span2Cap64p13_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p13_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p13_3.orders model_Hlawka330_advB2Span2Cap64p13_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p13_3.orders model_Hlawka330_advB2Span2Cap64p13_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p13_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_7_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p13_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p13_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p13_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p13_3.signs i (model_Hlawka330_advB2Span2Cap64p13_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p13_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p13_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p13_3 valid_Hlawka330_advB2Span2Cap64p13_3
private def cap_Hlawka330_advB2Span2Cap64p13_4_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p13_4_2_valid : cap_Hlawka330_advB2Span2Cap64p13_4_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p13_4_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p13_4 : ChartReplay 128 25 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 81387018545395927910020263518236348773679878929229117263471015615686987968674062882682174199104760612077767690631731947687006106725911022142056807610234947640183810773759249098077331852517498600494638492904260982535623901960050709872211667081169457087511876027297656992603996158618141124554625729026722637915312167141939083641328770493495428982934297721300082226480644170758161539197615201826769302050112795787548382669511700307655064179564283280348249140194160674095133051723225209356915230404265445790282442600573054922312973724877762193436280018014077341475248197921316459039096186979054900472534231142913834318159116493427638620114825300125753 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p13_3_0,cap_Hlawka330_advB2Span2Cap64p13_3_1,cap_Hlawka330_advB2Span2Cap64p13_4_2,cap_Hlawka330_advB2Span2Cap64p13_3_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p13_4_0 : ReplayLeaf 25 4 := (decodeReplayLeaf 16 1509561603828081358331053934955566535233438759239257999783661545579046773584820304788740315983207007466401916576492765925389214431730228249582225392806420800754853959855581318398360858452550218436380491313087980189120227247724296718938675864862976 (-2142955663017688139283/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_4_1 : ReplayLeaf 25 4 := (decodeReplayLeaf 16 451809004484760621927968620900501293322611289944025761636229418603342627836106321040742299115188001937231951543112316140171152998305974639925229611937423455168356520186894051230821632001515183253723694727905067974233445840269650303882363612479618 (-2164302057171794900487/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_4_2 : ReplayLeaf 25 4 := (decodeReplayLeaf 16 370630695352890489048338447102979224322905841245097350964715164418758122674866172935861694838745828033868820189815347415949180766098481961518198242396478207252194009285627356260847705054104705299616326473750196358143767445818002781783235205386370 (-272025408081037561281/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_4_3 : ReplayLeaf 25 4 := (decodeReplayLeaf 16 330131858521510630361676700313521947591946379278346375280420538601469730500030852127708656881121369132033252675868237794488357053501574327920698253201077617084135424201845488644237877690039690898380142249052790056263329736090535701108837886394625 (-214802724097165461381/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_4_4 : ReplayLeaf 25 4 := (decodeReplayLeaf 16 3667650097123525462751327742060723964883901021814170319222886408472605188781460804601195535683549623391093820195073689032443965562536454382113445230249150582490660630703481104121181730594698210094779051175466066458684854473776562302016827238744194 (-219216838488471669/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_4_5 : ReplayLeaf 25 4 := (decodeReplayLeaf 16 3390090271643714575275948957288435443792589217000644615343932149634020499416300454486236890621689930517722872892897794818589182016786421594416884519149274529424129943747392008314572866038428706906048035266803758556853286773913202865392616773533826 (-10986282338215145523/2500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p13_4 : ChartTree 25 4 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_4_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_4_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_4_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_4_3)))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p13_4_4))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p13_4_5)

private theorem support_Hlawka330_advB2Span2Cap64p13_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p13_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p13_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p13_4_0.Valid model_Hlawka330_advB2Span2Cap64p13_4 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p13_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_4_1_valid : leaf_Hlawka330_advB2Span2Cap64p13_4_1.Valid model_Hlawka330_advB2Span2Cap64p13_4 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p13_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_4_2_valid : leaf_Hlawka330_advB2Span2Cap64p13_4_2.Valid model_Hlawka330_advB2Span2Cap64p13_4 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p13_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_4_3_valid : leaf_Hlawka330_advB2Span2Cap64p13_4_3.Valid model_Hlawka330_advB2Span2Cap64p13_4 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p13_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_4_4_valid : leaf_Hlawka330_advB2Span2Cap64p13_4_4.Valid model_Hlawka330_advB2Span2Cap64p13_4 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p13_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_4_5_valid : leaf_Hlawka330_advB2Span2Cap64p13_4_5.Valid model_Hlawka330_advB2Span2Cap64p13_4 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_4) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p13_4_5 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p13_4 : tree_Hlawka330_advB2Span2Cap64p13_4.Valid model_Hlawka330_advB2Span2Cap64p13_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p13_4_0_valid,leaf_Hlawka330_advB2Span2Cap64p13_4_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p13_4_2_valid,leaf_Hlawka330_advB2Span2Cap64p13_4_3_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p13_4_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p13_4_5_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p13_4.orders model_Hlawka330_advB2Span2Cap64p13_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p13_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p13_4.orders model_Hlawka330_advB2Span2Cap64p13_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p13_4.orders model_Hlawka330_advB2Span2Cap64p13_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p13_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_4_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p13_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p13_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p13_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p13_4.signs i (model_Hlawka330_advB2Span2Cap64p13_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p13_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p13_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p13_4 valid_Hlawka330_advB2Span2Cap64p13_4
private def model_Hlawka330_advB2Span2Cap64p13_5 : ChartReplay 128 38 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 211669873823865811083397707995122585055168672416697148095292227951701231359014558803029355939549371024495771916657263586216767636421969379828778480037262484462681532891538688326750195948865583585573377689634538932333105909912028562229976244734135250065926047893802566518184570540140253723581707448823677313871586635842537369218190489292171272032540497140636355482489460768988934514250834455070474451174582574664791321146762617498225623702112763634706757207718217800174713385702842266457863818514433634555774542437170220589140126753325042718422238735148978431783698207789755522937461055458104534721093582721831708841335018101592587432728020048712539490331085206726294333613927159323343726234187521563946699484488205577903985242837877851012411237956362136471194211768380096714233724549026670070219322298927650059387683465595244102397589110019810326857879624033301622124946506111171475083714331217948888641390555357415344928196875441956457401591106717812186433642561766339025006392538617 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p13_3_0,cap_Hlawka330_advB2Span2Cap64p13_3_1,cap_Hlawka330_advB2Span2Cap64p13_3_2,cap_Hlawka330_advB2Span2Cap64p13_3_7,cap_Hlawka330_advB2Span2Cap64p13_3_6,cap_Hlawka330_advB2Span2Cap64p13_4_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p13_5_0 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 529198032086627067362870293890893944212329818232633161281008831037465801208791370544344165283360229509046325056578815813180586828813234761069520674106604746412941033206142355494252073491556404468377181040208192459332135566043988500430236820111616 (-537298076052220101/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_5_1 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 995697817713422410145107685200704219615434405754853278369845580667537939110049564562261077055751838518522976569721701378953051159142036709627184769421675628783900140935196129478507450397957832638546326155691558797222783537366844484245172753039490 (-541969447328850175251/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_5_2 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 906241585414034151684079050463245679477022678863955808571764858446937939055997906702411437002464375012340745492303484541803606224275991998063650369539673621985152310879941091250305444281664827894824227792362142258624572175351445543548418855993601 (-2189224942587460027659/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_5_3 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 347408553682445512638401443611538451037675686434564693042355896952249712109171139645851225154212604612531964300169805239939886932074154001199178867379355660812117827780945929502366962853249969924623859056535474952002766754079379848127744602112130 (-2142938190420676907793/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_5_4 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 2125210911163180228763803482904331434983134559507748888537885218568854127443193548816399429800038962928578730318777596828613602382174855046842648245245993232066733343538133188688793828122427742129095610065925956072591213098788657918038756771405954 (-536584355334536785137/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_5_5 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 1373461360317992442138463107054416357367284528025097096493109716469232780764543191719996641957569066199635127633553541651889213254221940285280414928863710358787090708668190083853126935835688570482294775329463580129445386935220158329727843499467011 (-440093657964827637867/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_5_6 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 3028125130609696469744982892229007269454286961777480666405773330771351281552102381606503748315764463855606167660726820104027773246934465363215949688633146928459565908335621797671920202661769638797722726245229470612008240234733254864744795405160577 (-1041518472898583062077/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_5_7 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 3495007988456274240845391990149484060875371016214615825457673940048344848885427904768631321571662792598921577879139020648784312653760382426093493854512114407535883782872966935949498834196408798318369395200464035042251521319303106797023832956153986 (-109836685345404417/25000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p13_5 : ChartTree 38 6 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_5_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_5_1))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_5_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_5_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p13_5_4)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_5_5)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_5_6))))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p13_5_7)

private theorem support_Hlawka330_advB2Span2Cap64p13_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p13_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p13_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p13_5_0.Valid model_Hlawka330_advB2Span2Cap64p13_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p13_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_5_1_valid : leaf_Hlawka330_advB2Span2Cap64p13_5_1.Valid model_Hlawka330_advB2Span2Cap64p13_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p13_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_5_2_valid : leaf_Hlawka330_advB2Span2Cap64p13_5_2.Valid model_Hlawka330_advB2Span2Cap64p13_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p13_5_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_5_3_valid : leaf_Hlawka330_advB2Span2Cap64p13_5_3.Valid model_Hlawka330_advB2Span2Cap64p13_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p13_5_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_5_4_valid : leaf_Hlawka330_advB2Span2Cap64p13_5_4.Valid model_Hlawka330_advB2Span2Cap64p13_5 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p13_5_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_5_5_valid : leaf_Hlawka330_advB2Span2Cap64p13_5_5.Valid model_Hlawka330_advB2Span2Cap64p13_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p13_5_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_5_6_valid : leaf_Hlawka330_advB2Span2Cap64p13_5_6.Valid model_Hlawka330_advB2Span2Cap64p13_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p13_5_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_5_7_valid : leaf_Hlawka330_advB2Span2Cap64p13_5_7.Valid model_Hlawka330_advB2Span2Cap64p13_5 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_5) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p13_5_7 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p13_5 : tree_Hlawka330_advB2Span2Cap64p13_5.Valid model_Hlawka330_advB2Span2Cap64p13_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p13_5_0_valid,leaf_Hlawka330_advB2Span2Cap64p13_5_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p13_5_2_valid,leaf_Hlawka330_advB2Span2Cap64p13_5_3_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p13_5_4_valid,⟨leaf_Hlawka330_advB2Span2Cap64p13_5_5_valid,leaf_Hlawka330_advB2Span2Cap64p13_5_6_valid⟩⟩⟩,leaf_Hlawka330_advB2Span2Cap64p13_5_7_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p13_5.orders model_Hlawka330_advB2Span2Cap64p13_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p13_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p13_5.orders model_Hlawka330_advB2Span2Cap64p13_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p13_5.orders model_Hlawka330_advB2Span2Cap64p13_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p13_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_4_2_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p13_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p13_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p13_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p13_5.signs i (model_Hlawka330_advB2Span2Cap64p13_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p13_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p13_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p13_5 valid_Hlawka330_advB2Span2Cap64p13_5
private def model_Hlawka330_advB2Span2Cap64p13_6 : ChartReplay 128 11 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 268321935078337014798685981645385292148079477385407587326710308890447880814981535097907846074419081231342285091739197153703797842279805945336849368378469303574357008784623688055462242493848621225208124335988278638656872089489880586844659675573907640131643613048893636994734339078452149 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p13_3_3,cap_Hlawka330_advB2Span2Cap64p13_3_0,cap_Hlawka330_advB2Span2Cap64p13_3_6,cap_Hlawka330_advB2Span2Cap64p13_3_1,cap_Hlawka330_advB2Span2Cap64p13_4_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p13_6_0 : ReplayLeaf 11 5 := (decodeReplayLeaf 16 2466219134007942476398877887003165802977306618224772793080461466190866471932886664161177177986255546959214911410938540325943608162827155336956116858014418589614727657274451768273339964125812876530943327617560749745235895211149809005468692252905728 (-11037822020285158563/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_6_1 : ReplayLeaf 11 5 := (decodeReplayLeaf 16 2548214717705672867505149904122986610763854069370051338704765266841540598054766964381244236134614763595848330997154303697928920270651705936451122473998975012058886728744478916659342121645023172162099522439678215411744080708156625449154591655870720 (-10651669104319554681/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_6_2 : ReplayLeaf 11 5 := (decodeReplayLeaf 16 3697182733046751346751814290878738122741743635134666794645611764372652312480067048299535105480379706419795077607564799559264915213792227877340344630015887073980612809447551355292820955245033773337945940150172759644758215213066264433556992675143810 (-212914688966138019/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_6_3 : ReplayLeaf 11 5 := (decodeReplayLeaf 16 3774537300558403911400409644374530458445275924814008848286656923708686910386419666952745340155427713052031188433902386960019621700102011517115638450495057725127147357163348171000582463094510483595977520027908798477215678196537244981699344823472258 (-2173694102306293787511/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p13_6 : ChartTree 11 5 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p13_6_0)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p13_6_1))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p13_6_2))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p13_6_3)

private theorem support_Hlawka330_advB2Span2Cap64p13_6 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p13_6.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p13_6_0_valid : leaf_Hlawka330_advB2Span2Cap64p13_6_0.Valid model_Hlawka330_advB2Span2Cap64p13_6 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p13_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_6_1_valid : leaf_Hlawka330_advB2Span2Cap64p13_6_1.Valid model_Hlawka330_advB2Span2Cap64p13_6 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p13_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_6_2_valid : leaf_Hlawka330_advB2Span2Cap64p13_6_2.Valid model_Hlawka330_advB2Span2Cap64p13_6 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_6) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p13_6_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_6_3_valid : leaf_Hlawka330_advB2Span2Cap64p13_6_3.Valid model_Hlawka330_advB2Span2Cap64p13_6 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_6) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p13_6_3 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p13_6 : tree_Hlawka330_advB2Span2Cap64p13_6.Valid model_Hlawka330_advB2Span2Cap64p13_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p13_6_0_valid,leaf_Hlawka330_advB2Span2Cap64p13_6_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p13_6_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p13_6_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_6 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p13_6.orders model_Hlawka330_advB2Span2Cap64p13_6.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p13_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p13_6.orders model_Hlawka330_advB2Span2Cap64p13_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p13_6.orders model_Hlawka330_advB2Span2Cap64p13_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p13_6.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_4_2_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p13_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p13_6.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p13_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p13_6.signs i (model_Hlawka330_advB2Span2Cap64p13_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p13_6 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p13_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p13_6 valid_Hlawka330_advB2Span2Cap64p13_6
private def model_Hlawka330_advB2Span2Cap64p13_7 : ChartReplay 128 66 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 12359157789624097153238126538181930149888212853092114004745237324423483654385976622511787096513630983433355304092827055236590768882551236134722048469950819164970783272354230163378282778258853802860141912094913866626154183241017091452803582947309485308855184558445207530120835654711686353351336944483266606655786602459874782391467658289716065589000981667499913598595142907575339757370357740521127809021227780837960261797719328511813795749677081135314188134883292636157710823327589242210927469804004064235169120092272720079320214157370818295096914053669450203713920322774540647014892656978446921490525372797313024990314769606182236512865855457653889840686494024634663221705603690186619894259118267259346724086652083264022271772375437221340989952467811826385170758414010407426892441752984546656682681138640500517995951616031337268479045459831953590446639116986418366646841134167744094816186296551652165847141297367977520096976411807083516671747322815243109875840356655508135422651691577359962997335577371259225472396091979373094942947482943904972550425639313878420442031715081139634244306149181650278827082903446608173772482034947258114339142737205530929169034564710159496473542760804281943829214159660483457188636365047935571171659306652612341066360455407918310694323112098883861295774093147402307758367514699143958451569557817360869896875081067448400096481463475473205921123538571426097722186334811873752486354595858989494737247415981051366278072178323042649463397928937042773404427087890822938445309803666259150691539046943815475841065217792281526293523750815225039843923245077102184602048801323700765451710931116867027046922530359790302023302464220308258613265331769785840109209960268466849560706224919511375 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p13_3_0,cap_Hlawka330_advB2Span2Cap64p13_3_1,cap_Hlawka330_advB2Span2Cap64p13_3_2,cap_Hlawka330_advB2Span2Cap64p13_3_3,cap_Hlawka330_advB2Span2Cap64p13_3_4,cap_Hlawka330_advB2Span2Cap64p13_4_2,cap_Hlawka330_advB2Span2Cap64p13_3_6,cap_Hlawka330_advB2Span2Cap64p13_3_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p13_7_0 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 369474706491384352418195378515976012810235805948487509174500609278034128944896125505310141734073824449500747810033007645473825487656337583005830266771059154976795164372878309431151303391603490642129596831158657197415934064243020192169876472135936 (-2158161133389172715499/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_7_1 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 320135645337887782634613226061903443902869129299225337589870125939809356213250887927090977750942246775560061361183012798685821298283904068983353682509159390509256558530575007079513003495126810046155227949363319658572991598124250906563493539983616 (-2752974817874525661/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_7_2 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 1255621786895521377208672615158434896033766694106032766507810636677033507340869586015710777529634290678453351522656824121543389066496276483041662901089766699120094723838981076151522358453929049377966190774516303649933136289833694339514329112924289 (-21809699776938954441/5000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_7_3 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 2687781443125192353052441074339282014641197410344625690851702889252313700842687942589022159097904460340828038109186259195688424034192849628464324727488353304336442113110803566661222092832144861064392165404758084232017749449186878042491389667115268 (-2157883987537362206763/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_7_4 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 1726915301867067416670852407155997438329989448539561329838066703714611506501650395563730632354042196357738566817775442815092993823355630415125960114674364945046532113652135389613438505357476586836677508252113338394926052925780102671148794557849728 (-10992254324050857171/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_7_5 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 1449174137650999193603507085913421447379564017794609728083758863965575470626036319949119401353004065534783516311244983608525963485818842820508460986394606756517423558247607936246181659484525038839407602961311192246543474232841669922640221450031232 (-27327242452602457911/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_7_6 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 1276171956204372558815269447977088093712069061039349265853633372114445989184065303018133439807618662382559114310406679271210845261790314805643303349049795037577388129448788742081177619646105080339679844374174486983897904688340830789454308264190085 (-435019574470475079381/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_7_7 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 3197027967855190343449488052286918228332339705204826385310408006745615926469238624638065639141830114929552468633489831496504141644818435137173389747718399653000331642282713640938955716225105447069335035167724819913597318129509163294697373332009090 (-108872236248341157/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_7_8 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 2253898171956035060451580018953190084039440642042940876074297472879132560209356130637045408701287424992968903015493587352574172472856318633419042661631223154096947588398478924649138935876379572832271413738765867283306519261521076768589345874969095 (-106068073952883171/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_7_9 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 1987123182601191520140793409752578835164987136088655574728049092167746575100593713135810399963848881185088135732812871403640506338679949535436097827145383868382411023888885039377710321691348538101745351176265712722190214958908503597626330630910080 (-550103481033512649333/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_7_10 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 2321260719840017196946236015136227554125129614417625452159975646304481105292074763638672911150642477026602286532198212115117953403973849655034168394879713910357642484337996591910188922199245081313197914242495889389202684569915796120813481865457792 (-32987100359919816729/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_7_11 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 2407791933839469461405169346656338212775538221884040737829404739529422907217003826596853704747636291290971617749136182728443515369805460829610211316853600822434473912670721499045628094244420475957582705993765573149260053123758570689476668040614018 (-210964504731953721/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_7_12 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 638521717576506518053525520599093916270299454593809130087220659016399638660752679776432208984313672150021929152813589502788095938257675195606884025758575399343278101019286561618414741092962342150972005443685515979538276734100026927876443876033031 (-43413402154789409463/10000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p13_7 : ChartTree 66 8 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_7_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_7_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p13_7_2))
      (.split 2 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_7_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_7_4))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p13_7_5)))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p13_7_6)
      (.split 2 false
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_7_7)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_7_8))
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p13_7_9)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p13_7_10))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p13_7_11))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_7_12))))

private theorem support_Hlawka330_advB2Span2Cap64p13_7 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p13_7.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p13_7_0_valid : leaf_Hlawka330_advB2Span2Cap64p13_7_0.Valid model_Hlawka330_advB2Span2Cap64p13_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p13_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_7_1_valid : leaf_Hlawka330_advB2Span2Cap64p13_7_1.Valid model_Hlawka330_advB2Span2Cap64p13_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p13_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_7_2_valid : leaf_Hlawka330_advB2Span2Cap64p13_7_2.Valid model_Hlawka330_advB2Span2Cap64p13_7 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p13_7_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_7_3_valid : leaf_Hlawka330_advB2Span2Cap64p13_7_3.Valid model_Hlawka330_advB2Span2Cap64p13_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p13_7_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_7_4_valid : leaf_Hlawka330_advB2Span2Cap64p13_7_4.Valid model_Hlawka330_advB2Span2Cap64p13_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p13_7_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_7_5_valid : leaf_Hlawka330_advB2Span2Cap64p13_7_5.Valid model_Hlawka330_advB2Span2Cap64p13_7 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p13_7_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_7_6_valid : leaf_Hlawka330_advB2Span2Cap64p13_7_6.Valid model_Hlawka330_advB2Span2Cap64p13_7 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_7) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p13_7_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_7_7_valid : leaf_Hlawka330_advB2Span2Cap64p13_7_7.Valid model_Hlawka330_advB2Span2Cap64p13_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p13_7_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_7_8_valid : leaf_Hlawka330_advB2Span2Cap64p13_7_8.Valid model_Hlawka330_advB2Span2Cap64p13_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p13_7_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_7_9_valid : leaf_Hlawka330_advB2Span2Cap64p13_7_9.Valid model_Hlawka330_advB2Span2Cap64p13_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p13_7_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_7_10_valid : leaf_Hlawka330_advB2Span2Cap64p13_7_10.Valid model_Hlawka330_advB2Span2Cap64p13_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p13_7_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_7_11_valid : leaf_Hlawka330_advB2Span2Cap64p13_7_11.Valid model_Hlawka330_advB2Span2Cap64p13_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p13_7_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_7_12_valid : leaf_Hlawka330_advB2Span2Cap64p13_7_12.Valid model_Hlawka330_advB2Span2Cap64p13_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p13_7_12 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p13_7 : tree_Hlawka330_advB2Span2Cap64p13_7.Valid model_Hlawka330_advB2Span2Cap64p13_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p13_7_0_valid,leaf_Hlawka330_advB2Span2Cap64p13_7_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p13_7_2_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p13_7_3_valid,leaf_Hlawka330_advB2Span2Cap64p13_7_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p13_7_5_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p13_7_6_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p13_7_7_valid,leaf_Hlawka330_advB2Span2Cap64p13_7_8_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p13_7_9_valid,leaf_Hlawka330_advB2Span2Cap64p13_7_10_valid⟩,leaf_Hlawka330_advB2Span2Cap64p13_7_11_valid⟩,leaf_Hlawka330_advB2Span2Cap64p13_7_12_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_7 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p13_7.orders model_Hlawka330_advB2Span2Cap64p13_7.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p13_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p13_7.orders model_Hlawka330_advB2Span2Cap64p13_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p13_7.orders model_Hlawka330_advB2Span2Cap64p13_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p13_7.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_4_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_7_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p13_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p13_7.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p13_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p13_7.signs i (model_Hlawka330_advB2Span2Cap64p13_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p13_7 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p13_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p13_7 valid_Hlawka330_advB2Span2Cap64p13_7
private def model_Hlawka330_advB2Span2Cap64p13_8 : ChartReplay 128 44 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 18235201654922775503906505980707525055823090914783855054675575016990603544588398877746319367083231233111882153707075394162264348516918553031198632307461117626658079047153548362556880237847873906822060801434670253721690484856534112869018093396401390222869923807931394310706465587970365031885147941600946237772268133989366013673246942859259791699598993583410433237077246440332531076154847380252049527334515879015728165657646413364585671816282766318327010042997609210158197360452857671475131615281778539203491342523327817851603564656220427045982277242069051192186629385768461459900683575208525654280153299955460052742371015945904961823671706585937540848984906452301305106459347083374297423234512271713465052026067700714449050304351317232469620888833887497509379989057383231605230094885531545139032565104762118325300189135686790334632463310595849408266517225914813512539361944299676329770690302397668437630735251309644163650724912077332566584730401565156753044985231565324579937076198977154201116119571305625191303479577785156761187610235521935147428907090235941015219062149200301154333502768995230586558534039490421301429286278839191506128065 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p13_3_0,cap_Hlawka330_advB2Span2Cap64p13_3_6,cap_Hlawka330_advB2Span2Cap64p13_3_1,cap_Hlawka330_advB2Span2Cap64p13_4_2,cap_Hlawka330_advB2Span2Cap64p13_3_2,cap_Hlawka330_advB2Span2Cap64p13_3_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p13_8_0 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 393174679117967209934566443402492494862153983372382509882747184955574118100304318776651536543135023546573711241896943636553179393995312186329930421798516199173668144695797652325185183271157690755318618451868531734259936290711706972955326493323520 (-2162465836221205706613/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_8_1 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 1308261697521812884957298858278960234590298658646969828065630540477036374390199050059020354871511433674434592165746093786757762026163528313166232572751744185042007507809225864021836975170109107331377583517887228433239532738519498046647271662207106 (-270152166409638203019/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_8_2 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 380689499312615254805310825848194558480523774358288467609187294559202531030412186959222289008458566746188400705106173702607899165561079500155665193581828988211537601674590017114942287848498892209656603646865966623413575321599591253760386447331584 (-1093201926516355380801/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_8_3 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 275909622860910716851582789448975081949036412464007992517116508169025934505192643496583429453595263074530076172341414837089752073222549773251318029817047569964774699933730387064918650280450125754939147316428288837498577944723546646407885381632258 (-430237625112101202489/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_8_4 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 3651700284740871407601916920118490925500394566967104012921464539424047478856006557823017481839641183791959675090881633074144901136940924087294812056248589671637658472333940339094953580624568595456040423751208929890714124225642189367126565813301378 (-210295430572664793/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_8_5 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 1449059895809973566622150330687370123585450255211510704652837737147939558715148246163661936450607332426322111031250961276989607130428111354820244735601900472717348223668519247738994155638865369495213898967807857437343765905809415912875518746321026 (-2196879402142217786499/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_8_6 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 2996368659779242967989488848059379148580134165986405039351697411763135874278298382345226913575926705783771135860483115927205007519233595903905561041369296358691333185811817984971157135141754636987561168305802938326157138838254825430253302837153922 (-1059865202055356390127/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_8_7 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 1532481991798507995110377093009095606430263897692365273609223325099211119487986484372956050366894364687429352868826347694753646064777786182123759981919023039019802306195546741075180700811092523383259333795762552013948543538724650055368426872524930 (-2205805774297566739833/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_8_8 : ReplayLeaf 44 6 := (decodeReplayLeaf 16 3494704489611853047551713340426277278257144064419724541967574639106482998276257522814172964573619393142424581505423890141612392125592927864371615720976614803424950779347232631985854137982737165878585769212114143485028262430908182789254327109415042 (-10062715024165917/2500000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p13_8 : ChartTree 44 6 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_8_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_8_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_8_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_8_3)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p13_8_4)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p13_8_5)))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p13_8_6)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p13_8_7))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p13_8_8))

private theorem support_Hlawka330_advB2Span2Cap64p13_8 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p13_8.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p13_8_0_valid : leaf_Hlawka330_advB2Span2Cap64p13_8_0.Valid model_Hlawka330_advB2Span2Cap64p13_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p13_8_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_8_1_valid : leaf_Hlawka330_advB2Span2Cap64p13_8_1.Valid model_Hlawka330_advB2Span2Cap64p13_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p13_8_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_8_2_valid : leaf_Hlawka330_advB2Span2Cap64p13_8_2.Valid model_Hlawka330_advB2Span2Cap64p13_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p13_8_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_8_3_valid : leaf_Hlawka330_advB2Span2Cap64p13_8_3.Valid model_Hlawka330_advB2Span2Cap64p13_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p13_8_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_8_4_valid : leaf_Hlawka330_advB2Span2Cap64p13_8_4.Valid model_Hlawka330_advB2Span2Cap64p13_8 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p13_8_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_8_5_valid : leaf_Hlawka330_advB2Span2Cap64p13_8_5.Valid model_Hlawka330_advB2Span2Cap64p13_8 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p13_8_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_8_6_valid : leaf_Hlawka330_advB2Span2Cap64p13_8_6.Valid model_Hlawka330_advB2Span2Cap64p13_8 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p13_8_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_8_7_valid : leaf_Hlawka330_advB2Span2Cap64p13_8_7.Valid model_Hlawka330_advB2Span2Cap64p13_8 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p13_8_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_8_8_valid : leaf_Hlawka330_advB2Span2Cap64p13_8_8.Valid model_Hlawka330_advB2Span2Cap64p13_8 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_8) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p13_8_8 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p13_8 : tree_Hlawka330_advB2Span2Cap64p13_8.Valid model_Hlawka330_advB2Span2Cap64p13_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p13_8_0_valid,leaf_Hlawka330_advB2Span2Cap64p13_8_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p13_8_2_valid,leaf_Hlawka330_advB2Span2Cap64p13_8_3_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p13_8_4_valid,leaf_Hlawka330_advB2Span2Cap64p13_8_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p13_8_6_valid,leaf_Hlawka330_advB2Span2Cap64p13_8_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p13_8_8_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_8 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p13_8.orders model_Hlawka330_advB2Span2Cap64p13_8.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p13_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p13_8.orders model_Hlawka330_advB2Span2Cap64p13_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p13_8.orders model_Hlawka330_advB2Span2Cap64p13_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p13_8.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_4_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_7_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p13_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p13_8.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p13_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p13_8.signs i (model_Hlawka330_advB2Span2Cap64p13_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p13_8 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p13_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p13_8 valid_Hlawka330_advB2Span2Cap64p13_8
private def model_Hlawka330_advB2Span2Cap64p13_9 : ChartReplay 128 37 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3202120682458147814951809698485027672902567772295348098732054747391081184348174037890977973857927348085152586232064132019281626500803337125381074531371002522020523384529385138397787136561851035086015624594692303322883750535494693736591322183991199897741395081255733463115933236903824769297511593421280673723910976919759503365336091072347763644674181111642723697235217984868000493025117838223214451265054694129698492322045156945398915114652368845690586712589447509109008798164205706553815022391606675310567283373874275441544703828407531213003645246155791506323884636806413014766375479027607377303769593399194269165539535368668403833236912865261404322739265322188532179636852041162607753881690894075789000784258679787186010421734896055819068330600462284015038706417961700666037554782452303258316520669997202757749619656287627123392625180670391321969062153289724748812052370265652274094892010356152025654350458580525258673845803562775523816983512234002311814637 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p13_3_0,cap_Hlawka330_advB2Span2Cap64p13_3_1,cap_Hlawka330_advB2Span2Cap64p13_4_2,cap_Hlawka330_advB2Span2Cap64p13_3_2,cap_Hlawka330_advB2Span2Cap64p13_3_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p13_9_0 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 370143695876908095609135748972180540596789962943062257850366726187607296999440423807332065251637151066940432989043507446996456082699805519482496684333822192400189544766676322164003545635452852817271416185184428690027312935286650433435948862615808 (-2163755647465774258257/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_9_1 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 1434562694743363236852512579986599109519288444806986809904396466670087104507861613867328041182996605720651815054488316767945488155412219373813557957504624826221500513350684098111280150143785664978071754878033221603245780672812265738368303187910786 (-1080587705848706155677/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_9_2 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 935452567781666996178356837860807367716829202353012038787557196035850154844735805337073617247361680256534532981621243243337462353301893122015113419226737425396546008906920969699214653723676195938273989411654437390474537106620385134444580160602369 (-1096886371340634764031/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_9_3 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 366761215321173203250707243518498120675691928345389317714011019918217703767915460717143192605590307898553114877701763349886320792909717005798444771206796646930512267409768427106795694881557857799176854249320450680775665261041635450815556993179778 (-1690200985437697071/390625000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_9_4 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 3218924555140855832931645352030656150160123564526179576150829968935818938826092177570072190576418194294895487044485926952873880655710746168905984519070537825625482840570402080561163617653781909552517188718509068981482320300404111050969287973634178 (-1100317547228523949953/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_9_5 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 1622873491262901428678832249486830260213935592272951783129217207838474685432247698049638764043300701882071404001880716293545658815121172143628514919401318302856411744266197004614458171875782775392549032513340110449250618062439406560955509664424065 (-215625836074062317469/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_9_6 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 1566279760641088722038597098013706638295418300644543491775906788920202358600179165629089109762477943581286638331525912923049266264626012175354842307121155023200389650766067879419157714178856250592897961428198597626120922275241563710955096141922564 (-2199616636162221828969/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_9_7 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 3488175774167985081984234991941959046723400077539662517969427492261785424206011362394158362394692675142821092991704374268000406067223907158462535217574955548058464357120605912149661723604288334320264385207729022218896997995234170287866269620682881 (-209583416795788329/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p13_9_8 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 3331146013840448576720631486615675402612989241415330120077052400583937811052385694458581278591761388901981127637521289177638999440596599286856135805092345979518107160806717485149339906472760945165342911421373715807161886934680007005826072862183554 (-23979404147504013/6250000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p13_9 : ChartTree 37 5 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_9_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_9_1))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_9_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_9_3)))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p13_9_4))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p13_9_5)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_9_6)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p13_9_7)))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p13_9_8))

private theorem support_Hlawka330_advB2Span2Cap64p13_9 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p13_9.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p13_9_0_valid : leaf_Hlawka330_advB2Span2Cap64p13_9_0.Valid model_Hlawka330_advB2Span2Cap64p13_9 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p13_9_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_9_1_valid : leaf_Hlawka330_advB2Span2Cap64p13_9_1.Valid model_Hlawka330_advB2Span2Cap64p13_9 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p13_9_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_9_2_valid : leaf_Hlawka330_advB2Span2Cap64p13_9_2.Valid model_Hlawka330_advB2Span2Cap64p13_9 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p13_9_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_9_3_valid : leaf_Hlawka330_advB2Span2Cap64p13_9_3.Valid model_Hlawka330_advB2Span2Cap64p13_9 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p13_9_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_9_4_valid : leaf_Hlawka330_advB2Span2Cap64p13_9_4.Valid model_Hlawka330_advB2Span2Cap64p13_9 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_9) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p13_9_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_9_5_valid : leaf_Hlawka330_advB2Span2Cap64p13_9_5.Valid model_Hlawka330_advB2Span2Cap64p13_9 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p13_9_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_9_6_valid : leaf_Hlawka330_advB2Span2Cap64p13_9_6.Valid model_Hlawka330_advB2Span2Cap64p13_9 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p13_9_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_9_7_valid : leaf_Hlawka330_advB2Span2Cap64p13_9_7.Valid model_Hlawka330_advB2Span2Cap64p13_9 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p13_9_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p13_9_8_valid : leaf_Hlawka330_advB2Span2Cap64p13_9_8.Valid model_Hlawka330_advB2Span2Cap64p13_9 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p13_9) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p13_9_8 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p13_9 : tree_Hlawka330_advB2Span2Cap64p13_9.Valid model_Hlawka330_advB2Span2Cap64p13_9 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p13_9_0_valid,leaf_Hlawka330_advB2Span2Cap64p13_9_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p13_9_2_valid,leaf_Hlawka330_advB2Span2Cap64p13_9_3_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p13_9_4_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p13_9_5_valid,⟨leaf_Hlawka330_advB2Span2Cap64p13_9_6_valid,leaf_Hlawka330_advB2Span2Cap64p13_9_7_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p13_9_8_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_9 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p13_9.orders model_Hlawka330_advB2Span2Cap64p13_9.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p13_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p13_9.orders model_Hlawka330_advB2Span2Cap64p13_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p13_9.orders model_Hlawka330_advB2Span2Cap64p13_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p13_9.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_4_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p13_3_7_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p13_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p13_9.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p13_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p13_9.signs i (model_Hlawka330_advB2Span2Cap64p13_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p13_9 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p13_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p13_9 valid_Hlawka330_advB2Span2Cap64p13_9
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 10) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 10 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 10 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p13_9 p ha hb X h

#print axioms solution
