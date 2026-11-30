-- Prove2me | solution 1 for Hlawka330.advB0Span2p102
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:46:02.975517+00:00
-- url     : https://prove2.me/submissions/7b4f66ca-9ee2-461a-87af-eb19f17826eb

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223477649556, 10223477649559), (10448423173084, 10448423173087), (10674823751849, 10674823751852),
  (10902666869347, 10902666869350), (11131940299822, 11131940299825), (11362632097386, 11362632097389), (11594730585690, 11594730585693),
  (11828224348120, 11828224348123), (12063102218483, 12063102218486), (12299353272145, 12299353272148), (12536966817608, 12536966817611),
  (12775932388473, 12775932388476), (13016239735805, 13016239735808), (13257878820831, 13257878820834), (13500839807988, 13500839807991),
  (13745113058283, 13745113058286), (13990689122948, 13990689122951), (14237558737375, 14237558737378), (14485712815324, 14485712815327),
  (14735142443371, 14735142443374), (14985838875600, 14985838875603), (15237793528514, 15237793528517), (15490997976162, 15490997976165),
  (15745443945467, 15745443945470), (16001123311737, 16001123311740), (16258028094367, 16258028094370), (16516150452704, 16516150452707),
  (16775482682082, 16775482682085), (17036017210001, 17036017210004), (17297746592466, 17297746592469), (17560663510457, 17560663510460),
  (17824760766533, 17824760766536), (18090031281565, 18090031281568), (18356468091590, 18356468091593), (18624064344776, 18624064344779),
  (18892813298502, 18892813298505), (19162708316539, 19162708316542), (19433742866335, 19433742866338), (19705910516385, 19705910516388),
  (19979204933711, 19979204933714), (20253619881407, 20253619881410), (20529149216286, 20529149216289), (20805786886596, 20805786886599),
  (21083526929815, 21083526929818), (21362363470522, 21362363470525), (21642290718334, 21642290718337), (21923302965910, 21923302965913),
  (22205394587026, 22205394587029), (22488560034703, 22488560034706), (22772793839397, 22772793839400), (23058090607252, 23058090607255),
  (23344445018396, 23344445018399), (23631851825303, 23631851825306), (23920305851190, 23920305851193), (24209801988478, 24209801988481),
  (24500335197289, 24500335197292), (24791900503988, 24791900503991), (25084492999777, 25084492999780), (25378107839321, 25378107839324),
  (25672740239415, 25672740239418), (25968385477698, 25968385477701), (26265038891391, 26265038891394), (26562695876083, 26562695876086),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span2N64 : supportGridAdverse375BLower330B0Span2N64.Valid (67/47:ℚ) (67/47:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩

private def model_adv330B0Span2p102_0 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1820747965558332643876855001582718262510168691485742989521006885183724405976431474049319397655860158200640941413559830613784703760 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p102_0_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3594390237459219627982544186008124568742373708032649393820967495349101915031110441439861799841360904760772246211747860505398383910854840985853773301828613234151315460976566713695545624128549657068075164163450158274125239360053267124148961428389931 (-82798014523559223/20000000000000000:ℚ) true)

private def tree_adv330B0Span2p102_0 : ChartTree 5 0 :=
  .leaf leaf_adv330B0Span2p102_0_0

private theorem support_adv330B0Span2p102_0 : ∀ j, ((model_adv330B0Span2p102_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p102_0_0_valid : leaf_adv330B0Span2p102_0_0.Valid model_adv330B0Span2p102_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_0) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p102_0_0 (by decide +kernel)

private theorem valid_adv330B0Span2p102_0 : tree_adv330B0Span2p102_0.Valid model_adv330B0Span2p102_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p102_0_0_valid

theorem middlePrimal_replay_adv330B0Span2p102_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p102_0.orders model_adv330B0Span2p102_0.signs := by
    simpa only [model_adv330B0Span2p102_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p102_0.orders model_adv330B0Span2p102_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p102_0.orders model_adv330B0Span2p102_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p102_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p102_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p102_0.extra.bound := by
    simp only [model_adv330B0Span2p102_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p102_0.signs i (model_adv330B0Span2p102_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p102_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p102_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p102_0 valid_adv330B0Span2p102_0

private def model_adv330B0Span2p102_1 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1846104068646285893152572128516746592421924982414293672644649958907314829587125696892751383171137973222425272214293258360464005888 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p102_1_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3568980075412191369925481752273427364813972671825315108437618485610937312260969618085756368447258131434301774070735672195302965624463646337045015179615945900074040279402870222650556232688173934026272511615001865847000859126861227194575626151309355 (-1027658533861977272721/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p102_1 : ChartTree 5 0 :=
  .leaf leaf_adv330B0Span2p102_1_0

private theorem support_adv330B0Span2p102_1 : ∀ j, ((model_adv330B0Span2p102_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p102_1_0_valid : leaf_adv330B0Span2p102_1_0.Valid model_adv330B0Span2p102_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p102_1_0 (by decide +kernel)

private theorem valid_adv330B0Span2p102_1 : tree_adv330B0Span2p102_1.Valid model_adv330B0Span2p102_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p102_1_0_valid

theorem middlePrimal_replay_adv330B0Span2p102_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p102_1.orders model_adv330B0Span2p102_1.signs := by
    simpa only [model_adv330B0Span2p102_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p102_1.orders model_adv330B0Span2p102_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p102_1.orders model_adv330B0Span2p102_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p102_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p102_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p102_1.extra.bound := by
    simp only [model_adv330B0Span2p102_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p102_1.signs i (model_adv330B0Span2p102_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p102_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p102_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p102_1 valid_adv330B0Span2p102_1

private def model_adv330B0Span2p102_2 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1786855709633401567372288845638674474595590626989196 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p102_2_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 730827754191465244834365418416160517668093103580878158748235416935623755947177949563821234116353996593675851568221732393090043077356435267612659434875371010163625284472202234345072059341983267625910408534721804964571294490468888577 (-471470444532266497/125000000000000000:ℚ) true)

private def tree_adv330B0Span2p102_2 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p102_2_0

private theorem support_adv330B0Span2p102_2 : ∀ j, ((model_adv330B0Span2p102_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p102_2_0_valid : leaf_adv330B0Span2p102_2_0.Valid model_adv330B0Span2p102_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p102_2_0 (by decide +kernel)

private theorem valid_adv330B0Span2p102_2 : tree_adv330B0Span2p102_2.Valid model_adv330B0Span2p102_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p102_2_0_valid

theorem middlePrimal_replay_adv330B0Span2p102_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p102_2.orders model_adv330B0Span2p102_2.signs := by
    simpa only [model_adv330B0Span2p102_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p102_2.orders model_adv330B0Span2p102_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p102_2.orders model_adv330B0Span2p102_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p102_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p102_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p102_2.extra.bound := by
    simp only [model_adv330B0Span2p102_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p102_2.signs i (model_adv330B0Span2p102_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p102_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p102_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p102_2 valid_adv330B0Span2p102_2

private def model_adv330B0Span2p102_3 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1856054809988413413574700641564429417334306973809640 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p102_3_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 689176951576220919471684200844293814729601829429688358935867423264715306624723259010777722127153213948243248012557510633814501650165814641334823666842495767223755722166231804779337081535615094659825839859136682524335370291358150657 (-969731416738883917649/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p102_3 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p102_3_0

private theorem support_adv330B0Span2p102_3 : ∀ j, ((model_adv330B0Span2p102_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p102_3_0_valid : leaf_adv330B0Span2p102_3_0.Valid model_adv330B0Span2p102_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p102_3_0 (by decide +kernel)

private theorem valid_adv330B0Span2p102_3 : tree_adv330B0Span2p102_3.Valid model_adv330B0Span2p102_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p102_3_0_valid

theorem middlePrimal_replay_adv330B0Span2p102_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p102_3.orders model_adv330B0Span2p102_3.signs := by
    simpa only [model_adv330B0Span2p102_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p102_3.orders model_adv330B0Span2p102_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p102_3.orders model_adv330B0Span2p102_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p102_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p102_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p102_3.extra.bound := by
    simp only [model_adv330B0Span2p102_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p102_3.signs i (model_adv330B0Span2p102_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p102_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p102_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p102_3 valid_adv330B0Span2p102_3

private def model_adv330B0Span2p102_4 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 16410769785669706461158417 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p102_4_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 14 189987266993769543503376233526666769182012286810340257464145618041205556425754984977012385020964629664256793767975299189086659627078577667545538168104922112643419994105494536004628511794297123233149513398208001089537 (-980366372390173969/250000000000000000:ℚ) true)

private def tree_adv330B0Span2p102_4 : ChartTree 1 0 :=
  .leaf leaf_adv330B0Span2p102_4_0

private theorem support_adv330B0Span2p102_4 : ∀ j, ((model_adv330B0Span2p102_4.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p102_4_0_valid : leaf_adv330B0Span2p102_4_0.Valid model_adv330B0Span2p102_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p102_4_0 (by decide +kernel)

private theorem valid_adv330B0Span2p102_4 : tree_adv330B0Span2p102_4.Valid model_adv330B0Span2p102_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p102_4_0_valid

theorem middlePrimal_replay_adv330B0Span2p102_4 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p102_4.orders model_adv330B0Span2p102_4.signs := by
    simpa only [model_adv330B0Span2p102_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p102_4.orders model_adv330B0Span2p102_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p102_4.orders model_adv330B0Span2p102_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p102_4.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p102_4.extra.eval (chartPoint p X)≤model_adv330B0Span2p102_4.extra.bound := by
    simp only [model_adv330B0Span2p102_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p102_4.signs i (model_adv330B0Span2p102_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p102_4 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p102_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p102_4 valid_adv330B0Span2p102_4

private def model_adv330B0Span2p102_5 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 16410769785669706461158417 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p102_5_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 14 202370267728234842629651043548357108951392618156274292118993411561801320403496730370692888052734261808010345751996319886003655789184445077023362785502423135093737779987893437519722966252761486387010293547650800914433 (-1960732788805126233/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p102_5 : ChartTree 1 0 :=
  .leaf leaf_adv330B0Span2p102_5_0

private theorem support_adv330B0Span2p102_5 : ∀ j, ((model_adv330B0Span2p102_5.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p102_5_0_valid : leaf_adv330B0Span2p102_5_0.Valid model_adv330B0Span2p102_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p102_5_0 (by decide +kernel)

private theorem valid_adv330B0Span2p102_5 : tree_adv330B0Span2p102_5.Valid model_adv330B0Span2p102_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p102_5_0_valid

theorem middlePrimal_replay_adv330B0Span2p102_5 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p102_5.orders model_adv330B0Span2p102_5.signs := by
    simpa only [model_adv330B0Span2p102_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p102_5.orders model_adv330B0Span2p102_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p102_5.orders model_adv330B0Span2p102_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p102_5.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p102_5.extra.eval (chartPoint p X)≤model_adv330B0Span2p102_5.extra.bound := by
    simp only [model_adv330B0Span2p102_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p102_5.signs i (model_adv330B0Span2p102_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p102_5 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p102_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p102_5 valid_adv330B0Span2p102_5
private def cap_adv330B0Span2p102_6_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p102_6_0_valid : cap_adv330B0Span2p102_6_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p102_6_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p102_6_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p102_6_1_valid : cap_adv330B0Span2p102_6_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p102_6_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p102_6_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p102_6_2_valid : cap_adv330B0Span2p102_6_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p102_6_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p102_6_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p102_6_3_valid : cap_adv330B0Span2p102_6_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p102_6_3) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p102_6_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p102_6_4_valid : cap_adv330B0Span2p102_6_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p102_6_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p102_6_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p102_6_5_valid : cap_adv330B0Span2p102_6_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p102_6_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p102_6_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(451176301351/625000000000:ℚ),(7048643/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p102_6_6_valid : cap_adv330B0Span2p102_6_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p102_6_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p102_6_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(46536669259/80000000000:ℚ),(49711611/100000000:ℚ),(34712277/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p102_6_7_valid : cap_adv330B0Span2p102_6_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p102_6_7) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p102_6_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p102_6_8_valid : cap_adv330B0Span2p102_6_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p102_6_8) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p102_6_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4128705228821/5000000000000:ℚ),(10199801/25000000:ℚ),(72769/6250000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p102_6_9_valid : cap_adv330B0Span2p102_6_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p102_6_9) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p102_6_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1609332908053/2000000000000:ℚ),(40601759/100000000:ℚ),(9989031/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p102_6_10_valid : cap_adv330B0Span2p102_6_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p102_6_10) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p102_6_11 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1761571684321/2000000000000:ℚ),(5958049/20000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p102_6_11_valid : cap_adv330B0Span2p102_6_11.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p102_6_11) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p102_6_12 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3578257317303/5000000000000:ℚ),(25904081/50000000:ℚ),(4778831/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p102_6_12_valid : cap_adv330B0Span2p102_6_12.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p102_6_12) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p102_6 : ChartReplay 64 80 13 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 3621145098703599224240886318362227676172550649390370624569376319964474399263346953594541432176493414991114448736714074341905044804243399555948628710842305804044764433688639684744082866022932675330362207832878024782600219964047999621709678548004786072242498514633719896140839843391654621322931314375392504114255775636921792005235963139892505593767182577353980631469794977092272503384156419840891421586826162390721714376635596809859888988952301635409850551923505168898924355006727530604821593269717204391338761833251688459771237596767673769943271617037656619081684543793882689368973680314384880412569769129485499460348913685976372954891761570642953666813213362658832789508195776281043214647587754763057523472366696536027846068975531324287860791049666626583985393632553976572765206477068003503144942390312119919696508983582510806980643392191897495685030602247710637641941620385532083743834782007128879328141486384685959121313685685547221800976763948156035302464869300656432713573892931936819158902863258430261609246402284641006009913770551470629288208183186049799997393646757184506892222554869203651669044148956912637782335834314205754021079705352629053069216812226058564517919556177785272091018676231952977724720609927835361357938243511374868608969891165686948053169373352561312317833448715223286549734340377166065903837181170073703041268119056158215407935970897861044318697026741151317084740862886288492302135457077295916459117166940046170290046027352551729005540675257609597490354638535856237047745146774212852476340437447132622644456900745145195037563054803203771182726181221101733026159973799193437884263566952513522998029814184625224206598312302210041187370829961339195028679299227926114722008122813921054956430452754647801414389021925061749300734131402161292965664138778456003974309816491558598536575859574158180514416148030010062772226903656189073888177746048282395098137291468157715761050487490406688273152292639553910808325926484135567986550707387120637476997948720967251834370426938455427284540348248757299193007986124741363086159611045987543179526118362593786472 j.val
  caps := ![cap_adv330B0Span2p102_6_0,cap_adv330B0Span2p102_6_1,cap_adv330B0Span2p102_6_2,cap_adv330B0Span2p102_6_3,cap_adv330B0Span2p102_6_4,cap_adv330B0Span2p102_6_5,cap_adv330B0Span2p102_6_6,cap_adv330B0Span2p102_6_7,cap_adv330B0Span2p102_6_8,cap_adv330B0Span2p102_6_9,cap_adv330B0Span2p102_6_10,cap_adv330B0Span2p102_6_11,cap_adv330B0Span2p102_6_12]
  extra := asRow 0 0

private def leaf_adv330B0Span2p102_6_0 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 2558981659588783807384243175456145981398228840334101252876734717529446353314691541200037589130467570569851327337640108188216680171428823203006011073957598697633593653905985587559716294886284641618540556159863756369807006913281188070810100073676929 (-16162345350453316677/3906250000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_1 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 3267510104616505753517224643248032629719107581910017770743347231903560729358051011550016173301163758624725790600683391827369888119620366856871453809747515624620541575617626487986457453955610058275637866907627204418837980632050545105581439779094657 (-2000226108193721142663/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_2 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 2618073759774552795089916988098902965208381539807579455692671167698442230178458241287126189784122862274297771693146459242957163149201813103068200216020951016411817102786047694843151522680652832384481184082740733996258996944519129557476994495758465 (-2084812478229235461843/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_3 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 1821211783330647450342660107401221263772329050379333281659189294474519983899583960962123824354106725040866091635701191927347474643068443456432351156801968194898018020763907682302177883436400363559232168691441227110704355897972626429166343300722948 (-2094258071902426170873/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_4 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 3354517586756212500673721492017016550857615130092368981618373168463085674500126764072103836371067022515287723914804606247477360880004419473529986525525590468692811405474072688674357326364464365448519503095336578887559136085018999701169013423734913 (-1931811658361895471/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_5 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 1859171929948296986494521113101984723602919098930798232389559200226461999625420865940969408671169479412596588536036397451745654764602572432379352760578880105431199757278908178220532141220225572287472453456857722440503889200860291716848773077442819 (-1048268192957585442609/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_6 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 2802121923880146949632737142747549470297255690005283438724898187981595053041871782591120672927945431679866082771628582245597167534058042372197546120259491041059952202515810784050116704095912475735205819525504394920833580094837877352766879941681281 (-82580666287327555653/20000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_7 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 1511673462977313444809314228554830010225713108248749741107632590777716965217294545648512772058729054158547517186313148426102191355252329677973049031378856982207002402227940643120845026656361629278587183001075882428069411746127449070744796918116481 (-413505249802561848813/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_8 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 1238552242979839139762241742375670683887318988977004537803828261303156953537414655892384336423835012634784872659703282378290993574396063125976788985330171600484551972085529355921438128228292463492672478494464372452901861854254249489266222607921281 (-209110115632931434839/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_9 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 2035537577690753866828380066570299144009380574229984242059480097241332609244527913204710153119547332288838498582400860447958034705060835822040570389169445482634782944354491132999507795207452569149837613150273050126725040912055674852287010213597443 (-2084232236522916739773/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_10 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 2918353672322490262271889131637031319687336885681643375068808476741153634026597482231479682301003243190651452119725875797492193728098245204065662115309812466385116086603300212989039190369275140453780522671185924027879921277981455831276744502661249 (-514586340264323664357/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_11 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 1452044353207314678016608314304575606140681836969657532818570606899269374260677238393245283139900214819768902128563110349472675424189987960145826356424816814800505411152646811111919830950827311625062025900721668840811963956520705958962225392271620 (-104060988115719884109/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_12 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 1982890946956166244558152150552510607400945807840715733789964741269480285497677183958686367618425848516525962926863419496371104168483197590599069201452375472877939131322453643590572865586735717497441774197639651420119072949149592154264693788704897 (-51830939320359129753/12500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_13 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 1514006877324851134451323965710133237804926307577648416026032839451649622069075250086758530324776653274569204731194091304390369970522701977046001050295333095615960317996096702174849821000419722992126009739652774345339317713696768439984727188304003 (-2095011919635624142017/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_14 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 1454302127266129331497780402587254640978264855107120056862764518015975627668520869673561930031633800106637562461247028496507624193909780356325680908281840253565043706448587699760392085344055479537378774416724298763819827892087964590568591563673866 (-2087248290158627936271/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_15 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 939510601549634182622408132398918279190728195223271009671557519669571040949220634578635505637487237043366195626432751017807219221952480388986191822606933855174044158177755732696426401374635526845378167662526393105868673830315701348309363615580426 (-2055666584843462351919/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_16 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 1808262186738818358465316451402370344095901565595390447133632583424883032630093165038590852038221841289323047044173222044773619177752999834339213140031997756802625762040443750080504643077127589155336358166736828179588633580731147629558506057846913 (-41587185491149989/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_17 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 1862371717327343789561656767134918340096610826362798850452460728465467137512150984207668468106972518689974598072334654214767861931470319518518727194714370944276152259099214087448283715049601271853403862930226815041257124108033165742548922376233089 (-41171586106637673/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_18 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 1633384964843052146968338329713384183378328884696536286080017560842580580636149572374254489504666454104058862124468757702525408257261803403324454026524560943988234975997375592805544188365519883086698218059780065199529295479349309827035895202238593 (-103113356782841054781/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_19 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 1077587963432934023846878461460489199996297108361695988919035767634187070822008231395698828168864546113535047870928981000784690203420724905629458008723906452181403735506912166360572095932043296544926726298666393111406900086454873055713854121812231 (-52205414164590755859/12500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_20 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 1693459893890524284090715063252762913817041680109185110679512357733017113395340937358604391346539393528021339350915872685706936377530140615200034056667225648697893518955888340161111454035338239130189542123772836778840760129904128599295476958920967 (-202705246955505854781/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_21 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 2504511899939293973194193319221500687709228917564079501731260028352128643034871832366999656953939430049872424853522213678614511678912481902984995995690171981201236992658122831945923128618206319358573651517965945129361260445616856940001427337212033 (-1987779683973284763/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_6_22 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 1643249406600830830778265111178829048796082127835987479364643399350739287402823898177981268709906965371878541265331967014284411633179028322719590996526961632738583920918876921849947790121297858492486216895537681258837161917425212155709833248022787 (-419011890393189045399/100000000000000000000:ℚ) true)

private def tree_adv330B0Span2p102_6 : ChartTree 80 13 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.leaf leaf_adv330B0Span2p102_6_0)
        (.split 1 false
          (.leaf leaf_adv330B0Span2p102_6_1)
          (.leaf leaf_adv330B0Span2p102_6_2)))
      (.split 0 true
        (.split 2 true
          (.leaf leaf_adv330B0Span2p102_6_3)
          (.leaf leaf_adv330B0Span2p102_6_4))
        (.split 2 true
          (.split 1 true
            (.leaf leaf_adv330B0Span2p102_6_5)
            (.split 1 false
              (.leaf leaf_adv330B0Span2p102_6_6)
              (.split 0 false
                (.leaf leaf_adv330B0Span2p102_6_7)
                (.leaf leaf_adv330B0Span2p102_6_8))))
          (.leaf leaf_adv330B0Span2p102_6_9))))
    (.split 0 false
      (.leaf leaf_adv330B0Span2p102_6_10)
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv330B0Span2p102_6_11)
            (.split 1 true
              (.leaf leaf_adv330B0Span2p102_6_12)
              (.split 0 true
                (.leaf leaf_adv330B0Span2p102_6_13)
                (.split 2 false
                  (.leaf leaf_adv330B0Span2p102_6_14)
                  (.leaf leaf_adv330B0Span2p102_6_15)))))
          (.split 1 false
            (.leaf leaf_adv330B0Span2p102_6_16)
            (.split 1 true
              (.leaf leaf_adv330B0Span2p102_6_17)
              (.split 0 false
                (.leaf leaf_adv330B0Span2p102_6_18)
                (.split 2 false
                  (.leaf leaf_adv330B0Span2p102_6_19)
                  (.leaf leaf_adv330B0Span2p102_6_20))))))
        (.split 0 true
          (.leaf leaf_adv330B0Span2p102_6_21)
          (.leaf leaf_adv330B0Span2p102_6_22))))

private theorem support_adv330B0Span2p102_6 : ∀ j, ((model_adv330B0Span2p102_6.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p102_6_0_valid : leaf_adv330B0Span2p102_6_0.Valid model_adv330B0Span2p102_6 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false) leaf_adv330B0Span2p102_6_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_1_valid : leaf_adv330B0Span2p102_6_1.Valid model_adv330B0Span2p102_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true).bisect 1 false false) leaf_adv330B0Span2p102_6_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_2_valid : leaf_adv330B0Span2p102_6_2.Valid model_adv330B0Span2p102_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true).bisect 1 false true) leaf_adv330B0Span2p102_6_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_3_valid : leaf_adv330B0Span2p102_6_3.Valid model_adv330B0Span2p102_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false) leaf_adv330B0Span2p102_6_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_4_valid : leaf_adv330B0Span2p102_6_4.Valid model_adv330B0Span2p102_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 2 true true) leaf_adv330B0Span2p102_6_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_5_valid : leaf_adv330B0Span2p102_6_5.Valid model_adv330B0Span2p102_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false) leaf_adv330B0Span2p102_6_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_6_valid : leaf_adv330B0Span2p102_6_6.Valid model_adv330B0Span2p102_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false) leaf_adv330B0Span2p102_6_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_7_valid : leaf_adv330B0Span2p102_6_7.Valid model_adv330B0Span2p102_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p102_6_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_8_valid : leaf_adv330B0Span2p102_6_8.Valid model_adv330B0Span2p102_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p102_6_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_9_valid : leaf_adv330B0Span2p102_6_9.Valid model_adv330B0Span2p102_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv330B0Span2p102_6_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_10_valid : leaf_adv330B0Span2p102_6_10.Valid model_adv330B0Span2p102_6 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false) leaf_adv330B0Span2p102_6_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_11_valid : leaf_adv330B0Span2p102_6_11.Valid model_adv330B0Span2p102_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_adv330B0Span2p102_6_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_12_valid : leaf_adv330B0Span2p102_6_12.Valid model_adv330B0Span2p102_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p102_6_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_13_valid : leaf_adv330B0Span2p102_6_13.Valid model_adv330B0Span2p102_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_adv330B0Span2p102_6_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_14_valid : leaf_adv330B0Span2p102_6_14.Valid model_adv330B0Span2p102_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false) leaf_adv330B0Span2p102_6_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_15_valid : leaf_adv330B0Span2p102_6_15.Valid model_adv330B0Span2p102_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_adv330B0Span2p102_6_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_16_valid : leaf_adv330B0Span2p102_6_16.Valid model_adv330B0Span2p102_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_adv330B0Span2p102_6_16 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_17_valid : leaf_adv330B0Span2p102_6_17.Valid model_adv330B0Span2p102_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p102_6_17 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_18_valid : leaf_adv330B0Span2p102_6_18.Valid model_adv330B0Span2p102_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_adv330B0Span2p102_6_18 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_19_valid : leaf_adv330B0Span2p102_6_19.Valid model_adv330B0Span2p102_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false false) leaf_adv330B0Span2p102_6_19 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_20_valid : leaf_adv330B0Span2p102_6_20.Valid model_adv330B0Span2p102_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false true) leaf_adv330B0Span2p102_6_20 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_21_valid : leaf_adv330B0Span2p102_6_21.Valid model_adv330B0Span2p102_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) leaf_adv330B0Span2p102_6_21 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_6_22_valid : leaf_adv330B0Span2p102_6_22.Valid model_adv330B0Span2p102_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true) leaf_adv330B0Span2p102_6_22 (by decide +kernel)

private theorem valid_adv330B0Span2p102_6 : tree_adv330B0Span2p102_6.Valid model_adv330B0Span2p102_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv330B0Span2p102_6_0_valid,⟨leaf_adv330B0Span2p102_6_1_valid,leaf_adv330B0Span2p102_6_2_valid⟩⟩,⟨⟨leaf_adv330B0Span2p102_6_3_valid,leaf_adv330B0Span2p102_6_4_valid⟩,⟨⟨leaf_adv330B0Span2p102_6_5_valid,⟨leaf_adv330B0Span2p102_6_6_valid,⟨leaf_adv330B0Span2p102_6_7_valid,leaf_adv330B0Span2p102_6_8_valid⟩⟩⟩,leaf_adv330B0Span2p102_6_9_valid⟩⟩⟩,⟨leaf_adv330B0Span2p102_6_10_valid,⟨⟨⟨leaf_adv330B0Span2p102_6_11_valid,⟨leaf_adv330B0Span2p102_6_12_valid,⟨leaf_adv330B0Span2p102_6_13_valid,⟨leaf_adv330B0Span2p102_6_14_valid,leaf_adv330B0Span2p102_6_15_valid⟩⟩⟩⟩,⟨leaf_adv330B0Span2p102_6_16_valid,⟨leaf_adv330B0Span2p102_6_17_valid,⟨leaf_adv330B0Span2p102_6_18_valid,⟨leaf_adv330B0Span2p102_6_19_valid,leaf_adv330B0Span2p102_6_20_valid⟩⟩⟩⟩⟩,⟨leaf_adv330B0Span2p102_6_21_valid,leaf_adv330B0Span2p102_6_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p102_6 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p102_6.orders model_adv330B0Span2p102_6.signs := by
    simpa only [model_adv330B0Span2p102_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p102_6.orders model_adv330B0Span2p102_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p102_6.orders model_adv330B0Span2p102_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p102_6.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p102_6_0_valid
    · exact cap_adv330B0Span2p102_6_1_valid
    · exact cap_adv330B0Span2p102_6_2_valid
    · exact cap_adv330B0Span2p102_6_3_valid
    · exact cap_adv330B0Span2p102_6_4_valid
    · exact cap_adv330B0Span2p102_6_5_valid
    · exact cap_adv330B0Span2p102_6_6_valid
    · exact cap_adv330B0Span2p102_6_7_valid
    · exact cap_adv330B0Span2p102_6_8_valid
    · exact cap_adv330B0Span2p102_6_9_valid
    · exact cap_adv330B0Span2p102_6_10_valid
    · exact cap_adv330B0Span2p102_6_11_valid
    · exact cap_adv330B0Span2p102_6_12_valid
  have hExtra : model_adv330B0Span2p102_6.extra.eval (chartPoint p X)≤model_adv330B0Span2p102_6.extra.bound := by
    simp only [model_adv330B0Span2p102_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p102_6.signs i (model_adv330B0Span2p102_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p102_6 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p102_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p102_6 valid_adv330B0Span2p102_6
private def cap_adv330B0Span2p102_7_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p102_7_9_valid : cap_adv330B0Span2p102_7_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p102_7_9) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p102_7 : ChartReplay 64 55 10 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 27693480452355444915872990496984360921452889024841118014991909528583902274966786315027150437873558575701343693971930339321884226155754698751384276435679335708560095197325255742034506699304688344591260571242569455343822602746341959968178937593182154471682866690556673647779223735887916940719235787007291815324365321698609928513187136777125013631905408166649941644720554882124407301089850748332306458776064404170794821765009146815195732279903518113996604539540145390015475466614807552737277881987496836495284300772393717085402543346340605069214641517365859752731799342550066785827482891988472346396571940962454161230333650679773531179134921645173537948516283553084216743010413331582974513085197377742142081564425165443507926967268713356767386954392591506156659282693939214608743255178162197985865852410663442804990114770621109787332059615635189786082227827404813750683906662528747027978729630848560909501289499535815150166042384837667639713812833122136175568880377323689315410456858563538913608311672985832979617677521705599799775114102480009692828650182523739323866156063396536732172337515649474216741198228357723594330323727400892144266488036319090630946136827226740671813185120993364603748918483358458406520283651810323734772977134833056026137276351837117497242624424582972777006984733941431157324201549630518593368859341383306213740348758088443778081954385519646142448846790488689444253609546125397285322420661690114893853 j.val
  caps := ![cap_adv330B0Span2p102_6_1,cap_adv330B0Span2p102_6_0,cap_adv330B0Span2p102_6_5,cap_adv330B0Span2p102_6_8,cap_adv330B0Span2p102_6_4,cap_adv330B0Span2p102_6_9,cap_adv330B0Span2p102_6_3,cap_adv330B0Span2p102_6_10,cap_adv330B0Span2p102_6_2,cap_adv330B0Span2p102_7_9]
  extra := asRow 0 0

private def leaf_adv330B0Span2p102_7_0 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 1982653971974484515612718465964057275285758693791518896185529872511557674382897982830253924795394402672123244232522530814895978306380021322728198780976576352509740572220966921809755759096251902468379523806654408738658116908412900705064516859359488 (-2097379463350851046923/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_7_1 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 2648323702141008413749492356627059284117848316368597042157062903173399673456660829356746861765622030408886156601324677185789214150316844300263697362712949673797433403733596013751191222860764468024813777325496836766168150228955787878421527157219586 (-516412883524023563103/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_7_2 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 1654124208826779236117982640130732912363986109785646105346285783379741405584007135048740648771964489619083706675791617777022991460648701271498625444227722323147021601559549069429106452729615046491279808535984622108201525562788762025548182979031300 (-1048447455523138039953/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_7_3 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 2277322151297732199867417638606818242586033164204065291573654231580699556080119886212926678384710830244665856342123067221224543312867840477177464171164464999474113487911536029444441148913902974976467239168165363643119572673991789854668490871365761 (-1005235540725211276827/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_7_4 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 1186476248417891180847725885533926250192364544733788797886761999500171157824660979038821793997394143506498491177115086048284278684333545606650383451607299711989857588569761432153034337422778832846524082411274431074139542708710469075971783099011202 (-2073303639508716978591/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_7_5 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 1867103272646893806857741560297236352235358039197787411644179111036374437234759532206497332579612626489360390757370371866932242750288675746244131944486005923682439246695845476148664634787143919494023443432956180986906742488127348443596119916257410 (-41256971708824804797/10000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_7_6 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 1386306196151817708282669918252121912702113997088913211490605018655961587697244162185172282684008532457387962840396924307434032214320375102632692547597856503556062579871217843737352378264990442508951195531993096396150787783170257911124977966649605 (-2094121833479949135921/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_7_7 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 1153369582805574054695295932278794009481319665433831014219322541744690049533001253051451010916553492082171067594641895993083843988802532608304439364327823661177579413998017067469707018980169036083848581012294816676997269632760705109541602334077058 (-1042784977859720331867/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_7_8 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 1014192727854927106434364059835623882474981215610648580119970106525488050000602179318460974975938278905933498214387369060036587183003662848220942023318037986365341215054085011013769085431045418737340823048276912516950353071706412457012993889984642 (-208509054768665219367/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_7_9 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 2397181429826217987954071018668046334129408120589433976872084148533499783132055022134944454456471010666266022479803151115808815935514612181538906821106007360005175251171427609616439037816506813432121203899571982030673476998599436485862729117810817 (-513087428592249739287/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_7_10 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 1838991861487402507468975380909292767922929454818106037879048291673628258997266257348721282691800269651120287310958279098905111608551349494965939247906493677003217918373819374015376573731339207506410393762474271422675234631296684493531308470714630 (-523423889936710641759/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_7_11 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 2029569183834698005656495443757255509099101946871550060743491935440702071908046169074527905127010371808250249077179213562535672207630732708589744097264072959975521339611291434235224002312867304767701096792865858164613459872317274936054568158965890 (-253975412437580537949/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_7_12 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 2294963555591827979153576728551607355625621546225966164179821004556123821896683657029407977385519224705120492391705879936592341497315446233391891827474786828101602633695067140523386942593035811530607137981739620990403912575652457711647890624123009 (-2035899320970709097691/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_7_13 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 1712294403923340379364863179490622462212340227241807642657517850827660252175931828204217912529568444376358829276277597719245906399280193838472761462030986253884491451590679333030652832715514325396882824169882145277452643688825245127815359744323714 (-1046168606071069102671/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p102_7_14 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 3338240963525552655110309003288390404359515310108444413874927992833251834223524413321930409505747221302240131695405377903490669293840284875288361873407724574890778789831381882191581231819352147300217297862986702244706656911009122012209408659095682 (-1922438214517583037/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p102_7 : ChartTree 55 10 :=
  .split 2 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv330B0Span2p102_7_0)
          (.split 0 false
            (.leaf leaf_adv330B0Span2p102_7_1)
            (.leaf leaf_adv330B0Span2p102_7_2)))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p102_7_3)
          (.split 1 false
            (.leaf leaf_adv330B0Span2p102_7_4)
            (.split 1 true
              (.leaf leaf_adv330B0Span2p102_7_5)
              (.split 2 true
                (.split 0 true
                  (.leaf leaf_adv330B0Span2p102_7_6)
                  (.leaf leaf_adv330B0Span2p102_7_7))
                (.leaf leaf_adv330B0Span2p102_7_8))))))
      (.split 0 false
        (.leaf leaf_adv330B0Span2p102_7_9)
        (.split 2 false
          (.leaf leaf_adv330B0Span2p102_7_10)
          (.leaf leaf_adv330B0Span2p102_7_11))))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv330B0Span2p102_7_12)
        (.leaf leaf_adv330B0Span2p102_7_13))
      (.leaf leaf_adv330B0Span2p102_7_14))

private theorem support_adv330B0Span2p102_7 : ∀ j, ((model_adv330B0Span2p102_7.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p102_7_0_valid : leaf_adv330B0Span2p102_7_0.Valid model_adv330B0Span2p102_7 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_adv330B0Span2p102_7_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_7_1_valid : leaf_adv330B0Span2p102_7_1.Valid model_adv330B0Span2p102_7 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p102_7_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_7_2_valid : leaf_adv330B0Span2p102_7_2.Valid model_adv330B0Span2p102_7 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p102_7_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_7_3_valid : leaf_adv330B0Span2p102_7_3.Valid model_adv330B0Span2p102_7 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false false) leaf_adv330B0Span2p102_7_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_7_4_valid : leaf_adv330B0Span2p102_7_4.Valid model_adv330B0Span2p102_7 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false false) leaf_adv330B0Span2p102_7_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_7_5_valid : leaf_adv330B0Span2p102_7_5.Valid model_adv330B0Span2p102_7 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p102_7_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_7_6_valid : leaf_adv330B0Span2p102_7_6.Valid model_adv330B0Span2p102_7 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_7) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_adv330B0Span2p102_7_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_7_7_valid : leaf_adv330B0Span2p102_7_7.Valid model_adv330B0Span2p102_7 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_7) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_adv330B0Span2p102_7_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_7_8_valid : leaf_adv330B0Span2p102_7_8.Valid model_adv330B0Span2p102_7 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_7) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p102_7_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_7_9_valid : leaf_adv330B0Span2p102_7_9.Valid model_adv330B0Span2p102_7 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false) leaf_adv330B0Span2p102_7_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_7_10_valid : leaf_adv330B0Span2p102_7_10.Valid model_adv330B0Span2p102_7 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false) leaf_adv330B0Span2p102_7_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_7_11_valid : leaf_adv330B0Span2p102_7_11.Valid model_adv330B0Span2p102_7 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true) leaf_adv330B0Span2p102_7_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_7_12_valid : leaf_adv330B0Span2p102_7_12.Valid model_adv330B0Span2p102_7 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p102_7_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_7_13_valid : leaf_adv330B0Span2p102_7_13.Valid model_adv330B0Span2p102_7 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p102_7_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p102_7_14_valid : leaf_adv330B0Span2p102_7_14.Valid model_adv330B0Span2p102_7 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p102_7) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true true) leaf_adv330B0Span2p102_7_14 (by decide +kernel)

private theorem valid_adv330B0Span2p102_7 : tree_adv330B0Span2p102_7.Valid model_adv330B0Span2p102_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p102_7_0_valid,⟨leaf_adv330B0Span2p102_7_1_valid,leaf_adv330B0Span2p102_7_2_valid⟩⟩,⟨leaf_adv330B0Span2p102_7_3_valid,⟨leaf_adv330B0Span2p102_7_4_valid,⟨leaf_adv330B0Span2p102_7_5_valid,⟨⟨leaf_adv330B0Span2p102_7_6_valid,leaf_adv330B0Span2p102_7_7_valid⟩,leaf_adv330B0Span2p102_7_8_valid⟩⟩⟩⟩⟩,⟨leaf_adv330B0Span2p102_7_9_valid,⟨leaf_adv330B0Span2p102_7_10_valid,leaf_adv330B0Span2p102_7_11_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p102_7_12_valid,leaf_adv330B0Span2p102_7_13_valid⟩,leaf_adv330B0Span2p102_7_14_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p102_7 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p102_7.orders model_adv330B0Span2p102_7.signs := by
    simpa only [model_adv330B0Span2p102_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p102_7.orders model_adv330B0Span2p102_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p102_7.orders model_adv330B0Span2p102_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p102_7.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p102_6_1_valid
    · exact cap_adv330B0Span2p102_6_0_valid
    · exact cap_adv330B0Span2p102_6_5_valid
    · exact cap_adv330B0Span2p102_6_8_valid
    · exact cap_adv330B0Span2p102_6_4_valid
    · exact cap_adv330B0Span2p102_6_9_valid
    · exact cap_adv330B0Span2p102_6_3_valid
    · exact cap_adv330B0Span2p102_6_10_valid
    · exact cap_adv330B0Span2p102_6_2_valid
    · exact cap_adv330B0Span2p102_7_9_valid
  have hExtra : model_adv330B0Span2p102_7.extra.eval (chartPoint p X)≤model_adv330B0Span2p102_7.extra.bound := by
    simp only [model_adv330B0Span2p102_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p102_7.signs i (model_adv330B0Span2p102_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p102_7 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p102_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p102_7 valid_adv330B0Span2p102_7
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 8) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,true],![true,true,false]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![true,false,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![true,false,false]],![![true,true,true],![false,true,true],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![true,true,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p102_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p102_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p102_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p102_3 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p102_4 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p102_5 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p102_6 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p102_7 p ha hb X h

#print axioms solution
