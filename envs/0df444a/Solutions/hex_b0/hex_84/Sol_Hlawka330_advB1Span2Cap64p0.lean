-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:40:31.998994+00:00
-- url     : https://prove2.me/submissions/9cd635fd-9881-48c2-a0b2-d482f80ba84e

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B1Span2N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110856949009, 10110856949012), (10222072544842, 10222072544845), (10333645175571, 10333645175574),
  (10445573248784, 10445573248787), (10557855191201, 10557855191204), (10670489448300, 10670489448303), (10783474483958, 10783474483961),
  (10896808780095, 10896808780098), (11010490836334, 11010490836337), (11124519169663, 11124519169666), (11238892314114, 11238892314117),
  (11353608820441, 11353608820444), (11468667255814, 11468667255817), (11584066203516, 11584066203519), (11699804262653, 11699804262656),
  (11815880047862, 11815880047865), (11932292189037, 11932292189040), (12049039331054, 12049039331057), (12166120133507, 12166120133510),
  (12283533270446, 12283533270449), (12401277430131, 12401277430134), (12519351314776, 12519351314779), (12637753640317, 12637753640320),
  (12756483136172, 12756483136175), (12875538545011, 12875538545014), (12994918622537, 12994918622540), (13114622137260, 13114622137263),
  (13234647870290, 13234647870293), (13354994615122, 13354994615125), (13475661177439, 13475661177442), (13596646374905, 13596646374908),
  (13717949036974, 13717949036977), (13839568004700, 13839568004703), (13961502130549, 13961502130552), (14083750278217, 14083750278220),
  (14206311322453, 14206311322456), (14329184148882, 14329184148885), (14452367653838, 14452367653841), (14575860744194, 14575860744197),
  (14699662337201, 14699662337204), (14823771360327, 14823771360330), (14948186751101, 14948186751104), (15072907456961, 15072907456964),
  (15197932435100, 15197932435103), (15323260652325, 15323260652328), (15448891084911, 15448891084914), (15574822718457, 15574822718460),
  (15701054547753, 15701054547756), (15827585576642, 15827585576645), (15954414817891, 15954414817894), (16081541293056, 16081541293059),
  (16208964032359, 16208964032362), (16336682074564, 16336682074567), (16464694466851, 16464694466854), (16593000264700, 16593000264703),
  (16721598531773, 16721598531776), (16850488339798, 16850488339801), (16979668768456, 16979668768459), (17109138905273, 17109138905276),
  (17238897845507, 17238897845510), (17368944692047, 17368944692050), (17499278555305, 17499278555308), (17629898553113, 17629898553116),
  (17760803810627, 17760803810630), (17891993460222, 17891993460225), (18023466641400, 18023466641403), (18155222500695, 18155222500698),
  (18287260191577, 18287260191580), (18419578874362, 18419578874365), (18552177716121, 18552177716124), (18685055890595, 18685055890598),
  (18818212578104, 18818212578107), (18951646965465, 18951646965468), (19085358245907, 19085358245910), (19219345618989, 19219345618992),
  (19353608290521, 19353608290524), (19488145472482, 19488145472485), (19622956382945, 19622956382948), (19758040245997, 19758040246000),
  (19893396291668, 19893396291671), (20029023755855, 20029023755858), (20164921880248, 20164921880251), (20301089912260, 20301089912263),
  (20437527104961, 20437527104964), (20574232716999, 20574232717002), (20711206012543, 20711206012546), (20848446261210, 20848446261213),
  (20985952738001, 20985952738004), (21123724723236, 21123724723239), (21261761502492, 21261761502495), (21400062366541, 21400062366544),
  (21538626611285, 21538626611288), (21677453537699, 21677453537702), (21816542451773, 21816542451776), (21955892664449, 21955892664452),
  (22095503491567, 22095503491570), (22235374253808, 22235374253811), (22375504276636, 22375504276639), (22515892890248, 22515892890251),
  (22656539429515, 22656539429518), (22797443233931, 22797443233934), (22938603647563, 22938603647566), (23080020018997, 23080020019000),
  (23221691701286, 23221691701289), (23363618051905, 23363618051908), (23505798432697, 23505798432700), (23648232209829, 23648232209832),
  (23790918753741, 23790918753744), (23933857439101, 23933857439104), (24077047644757, 24077047644760), (24220488753694, 24220488753697),
  (24364180152990, 24364180152993), (24508121233767, 24508121233770), (24652311391153, 24652311391156), (24796750024236, 24796750024239),
  (24941436536023, 24941436536026), (25086370333397, 25086370333400), (25231550827080, 25231550827083), (25376977431589, 25376977431592),
  (25522649565195, 25522649565198), (25668566649889, 25668566649892), (25814728111340, 25814728111343), (25961133378857, 25961133378860),
  (26107781885352, 26107781885355), (26254673067302, 26254673067305), (26401806364716, 26401806364719), (26549181221096, 26549181221099),
  (26696797083399, 26696797083402)
]

def supportGridAdverse375BLower330B1Span2N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B1Span2N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B1Span2N128 : supportGridAdverse375BLower330B1Span2N128.Valid (17/12:ℚ) (17/12:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (67/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2298713939301/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1582397958219/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12298713939301/10000000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12298713939301/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(67/20:ℚ)) ⟨12298713939301, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (173513898719/125000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(173513898719/125000000000:ℚ)) (y:=(3:ℚ)) (p:=(67/20:ℚ)) ⟨173513898719, 125000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (67/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(7609/6250:ℚ),(273273/125000:ℚ),(720403/1000000:ℚ),(2298713939301/10000000000000:ℚ),(1582397958219/10000000000000:ℚ)⟩

private def model_Hlawka330_advB1Span2Cap64p0_0 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2758922697784126878170831696293693981814831445371591 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p0_0_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 7 5492059957170945583162166026116906539606699736792756540083293123777419576534927356141388823702000172728320 (-1018290505140264411/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p0_0 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p0_0_0

private theorem support_Hlawka330_advB1Span2Cap64p0_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p0_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p0_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p0_0_0.Valid model_Hlawka330_advB1Span2Cap64p0_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_0) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p0_0_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p0_0 : tree_Hlawka330_advB1Span2Cap64p0_0.Valid model_Hlawka330_advB1Span2Cap64p0_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p0_0_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p0_0.orders model_Hlawka330_advB1Span2Cap64p0_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p0_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p0_0.orders model_Hlawka330_advB1Span2Cap64p0_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p0_0.orders model_Hlawka330_advB1Span2Cap64p0_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p0_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p0_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p0_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p0_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p0_0.signs i (model_Hlawka330_advB1Span2Cap64p0_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p0_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p0_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p0_0 valid_Hlawka330_advB1Span2Cap64p0_0

private def model_Hlawka330_advB1Span2Cap64p0_1 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 159175080736074991562421967045927860512126213268509330222112876983955368854415 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p0_1_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 11 113393269911162404988280722438648500877356460738392220596784170611087258810765125998032696247599955745751482344055226983200968852101259121822391515765727155542716506112 (-26614720477672629399/6250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p0_1 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p0_1_0

private theorem support_Hlawka330_advB1Span2Cap64p0_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p0_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p0_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p0_1_0.Valid model_Hlawka330_advB1Span2Cap64p0_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p0_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p0_1 : tree_Hlawka330_advB1Span2Cap64p0_1.Valid model_Hlawka330_advB1Span2Cap64p0_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p0_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p0_1.orders model_Hlawka330_advB1Span2Cap64p0_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p0_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p0_1.orders model_Hlawka330_advB1Span2Cap64p0_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p0_1.orders model_Hlawka330_advB1Span2Cap64p0_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p0_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p0_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p0_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p0_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p0_1.signs i (model_Hlawka330_advB1Span2Cap64p0_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p0_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p0_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p0_1 valid_Hlawka330_advB1Span2Cap64p0_1

private def model_Hlawka330_advB1Span2Cap64p0_2 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 13488149865350242636708663654246646956030714878806915355514858198847908034367049633700826260109346288827 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p0_2_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 11 444068270145848806803757998314157633649263806878138592803306704643264446212482887888116667448343714018314607713437543889751056148667770309668712481718839023661479403520 (-268860453388870199781/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p0_2 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p0_2_0

private theorem support_Hlawka330_advB1Span2Cap64p0_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p0_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p0_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p0_2_0.Valid model_Hlawka330_advB1Span2Cap64p0_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p0_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p0_2 : tree_Hlawka330_advB1Span2Cap64p0_2.Valid model_Hlawka330_advB1Span2Cap64p0_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p0_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p0_2.orders model_Hlawka330_advB1Span2Cap64p0_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p0_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p0_2.orders model_Hlawka330_advB1Span2Cap64p0_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p0_2.orders model_Hlawka330_advB1Span2Cap64p0_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p0_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p0_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p0_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p0_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p0_2.signs i (model_Hlawka330_advB1Span2Cap64p0_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p0_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p0_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p0_2 valid_Hlawka330_advB1Span2Cap64p0_2

private def model_Hlawka330_advB1Span2Cap64p0_3 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 288240099197826386550444274572822917300011165574765369116456427017720824356487 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p0_3_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 12 1761170837162250562584076347812030506009314173926252680972097139419825982205906870548177874424566559006809900092563284903018755841774810328652267885785301199134629997955849567289073664 (-1072612816679871787491/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p0_3 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p0_3_0

private theorem support_Hlawka330_advB1Span2Cap64p0_3 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p0_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p0_3_0_valid : leaf_Hlawka330_advB1Span2Cap64p0_3_0.Valid model_Hlawka330_advB1Span2Cap64p0_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p0_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p0_3 : tree_Hlawka330_advB1Span2Cap64p0_3.Valid model_Hlawka330_advB1Span2Cap64p0_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p0_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p0_3.orders model_Hlawka330_advB1Span2Cap64p0_3.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p0_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p0_3.orders model_Hlawka330_advB1Span2Cap64p0_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p0_3.orders model_Hlawka330_advB1Span2Cap64p0_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p0_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p0_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p0_3.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p0_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p0_3.signs i (model_Hlawka330_advB1Span2Cap64p0_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p0_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p0_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p0_3 valid_Hlawka330_advB1Span2Cap64p0_3
private def cap_Hlawka330_advB1Span2Cap64p0_4_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p0_4_0_valid : cap_Hlawka330_advB1Span2Cap64p0_4_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p0_4_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p0_4_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p0_4_1_valid : cap_Hlawka330_advB1Span2Cap64p0_4_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p0_4_1) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p0_4_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p0_4_2_valid : cap_Hlawka330_advB1Span2Cap64p0_4_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p0_4_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p0_4_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p0_4_3_valid : cap_Hlawka330_advB1Span2Cap64p0_4_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p0_4_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p0_4_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p0_4_4_valid : cap_Hlawka330_advB1Span2Cap64p0_4_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p0_4_4) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p0_4 : ChartReplay 128 30 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 246219284271041201328148441651875273795130981066491417955302284928275401875944397854534991405048321451742731972106418112881125164480027420717710021082069896687468815552926133597216321577598057746098506038153094132140933662666697460168747992997440085136461675656908226687218837273172371719841151471468384745809514300930930667690281957665322281021021617813062695119476716128696966794629313175118209873407430961288529529659677842258534229738136485800736490659358568372822482808221465449870222464223700101780012597371939193196403461837155083798852136904106318237066460235567016329158599647755336556589793194652896926186256784288738442953083725826090979413429275784803778246978453611276488717729545185855623889999563240498289662000103443604150839050757829193778344494260439331214118 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p0_4_0,cap_Hlawka330_advB1Span2Cap64p0_4_1,cap_Hlawka330_advB1Span2Cap64p0_4_2,cap_Hlawka330_advB1Span2Cap64p0_4_3,cap_Hlawka330_advB1Span2Cap64p0_4_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p0_4_0 : ReplayLeaf 30 5 := (decodeReplayLeaf 16 188897426226623465439017618702928691348427016576770317804662292067844106428397333150757860454302523963320382666370956608630106466025008199895308938852906814584159599720498378654008831174226433000756634188264750339362591745931505914605129024864385 (-262968179892056200401/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_4_1 : ReplayLeaf 30 5 := (decodeReplayLeaf 16 1148448614201040883056718381019408772875300436306339416719606498677731235451375445028015723020926480644427810926311352430420370210980439410498986354802659295962065290774549289477010960189445689729580391279247827532503983223154808428986428268634245 (-26885835462373608171/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_4_2 : ReplayLeaf 30 5 := (decodeReplayLeaf 16 139256402997656998176759131553064729729533650616297638999873087647862768489535081770791150366250019725887171508192904995348980387061388531889449668008461369026414597489686028307293156556353648060776308127378623637867499940261627260143649072128256 (-2103586331452653290037/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_4_3 : ReplayLeaf 30 5 := (decodeReplayLeaf 16 1083072144834663586048232896110548877937851979723612345850280643217003617582121242696876769409618627168452306907301425700078732790770494853938863069148440407797021529004350726606375983018945650461199475998249940982676284432346006057814180870516865 (-1028962810231388163447/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_4_4 : ReplayLeaf 30 5 := (decodeReplayLeaf 16 913893496632802965683602637611196590826386477872310396214893987108895157021588862996270902264802046716177885439844209815656186136564385164796843727135854676322280948817022107888562398147574359482253293077215392935189665278242638940317188156571907 (-2060059237869178465707/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_4_5 : ReplayLeaf 30 5 := (decodeReplayLeaf 16 1274278813137925133244093786549150233211847574740526658137558831364491682367581235553182180371342471136435798119787646716841281830656282085897014471898422293105650093200748060784800714502489025981293753793848545026158386907348121066674559589548289 (-1052987036549429229801/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_4_6 : ReplayLeaf 30 5 := (decodeReplayLeaf 13 29459801471732615222397924153845591919361771297079342600590677257680148394428337877337369767332081910185027117310004089730183037904900466862139092181960929008495379796195240480850068164166172596326660 (-534245032499443281681/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p0_4 : ChartTree 30 5 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p0_4_0)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p0_4_1))
    (.split 0 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p0_4_2)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p0_4_3))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p0_4_4)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_4_5)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_4_6))))

private theorem support_Hlawka330_advB1Span2Cap64p0_4 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p0_4.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p0_4_0_valid : leaf_Hlawka330_advB1Span2Cap64p0_4_0.Valid model_Hlawka330_advB1Span2Cap64p0_4 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p0_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_4_1_valid : leaf_Hlawka330_advB1Span2Cap64p0_4_1.Valid model_Hlawka330_advB1Span2Cap64p0_4 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p0_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_4_2_valid : leaf_Hlawka330_advB1Span2Cap64p0_4_2.Valid model_Hlawka330_advB1Span2Cap64p0_4 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p0_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_4_3_valid : leaf_Hlawka330_advB1Span2Cap64p0_4_3.Valid model_Hlawka330_advB1Span2Cap64p0_4 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p0_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_4_4_valid : leaf_Hlawka330_advB1Span2Cap64p0_4_4.Valid model_Hlawka330_advB1Span2Cap64p0_4 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p0_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_4_5_valid : leaf_Hlawka330_advB1Span2Cap64p0_4_5.Valid model_Hlawka330_advB1Span2Cap64p0_4 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p0_4_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_4_6_valid : leaf_Hlawka330_advB1Span2Cap64p0_4_6.Valid model_Hlawka330_advB1Span2Cap64p0_4 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p0_4_6 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p0_4 : tree_Hlawka330_advB1Span2Cap64p0_4.Valid model_Hlawka330_advB1Span2Cap64p0_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB1Span2Cap64p0_4_0_valid,leaf_Hlawka330_advB1Span2Cap64p0_4_1_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p0_4_2_valid,leaf_Hlawka330_advB1Span2Cap64p0_4_3_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p0_4_4_valid,⟨leaf_Hlawka330_advB1Span2Cap64p0_4_5_valid,leaf_Hlawka330_advB1Span2Cap64p0_4_6_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_4 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p0_4.orders model_Hlawka330_advB1Span2Cap64p0_4.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p0_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p0_4.orders model_Hlawka330_advB1Span2Cap64p0_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p0_4.orders model_Hlawka330_advB1Span2Cap64p0_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p0_4.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_4_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p0_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p0_4.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p0_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p0_4.signs i (model_Hlawka330_advB1Span2Cap64p0_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p0_4 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p0_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p0_4 valid_Hlawka330_advB1Span2Cap64p0_4
private def cap_Hlawka330_advB1Span2Cap64p0_5_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p0_5_0_valid : cap_Hlawka330_advB1Span2Cap64p0_5_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p0_5_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p0_5 : ChartReplay 128 20 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 25158872762056989255772386735121070554139398982754655957116327722543679652204542551500194026173000164219605351559360187853067767512726678017976463085945700133391345159804472555573808745954206460171126811647417404866672987661909475298797430977558067088105239812381868282263374870648663918291932160653120192785954819506972883771964920177804148606165844275941931799307206604093968061148699751763304055192123127121051235297277339358292917875511616318499133552728662381194278427511400008280667721366120148019161107366884058 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p0_5_0,cap_Hlawka330_advB1Span2Cap64p0_4_1,cap_Hlawka330_advB1Span2Cap64p0_4_3,cap_Hlawka330_advB1Span2Cap64p0_4_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p0_5_0 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 1056227708511281558045695288993094775001562386579285426405392973858487780334589157768407362668359598400712896616643287393646912772361807799439386000331781650734397157308344457829561176131203230021440164991635890096072894250941383893188067951964672 (-2151104140517607636633/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_5_1 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 723932184212607373294465868235505768476282680480847148095890417203264197700792148606663976499954886904107018755183543754286020303843522088403626695447253561211175849216711396202867661637663334668166037703558918876339805746042834520199745825657088 (-2151255614027150711109/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_5_2 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 2032458439697851448003757593528175902677013757018648375305099862032420138601123418758860501232571729880110314990843606680695137903126875405446541627888000860275361102663190342812722763349348299732110337508987386117697903302524676863566864212394115 (-26630065589503423479/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_5_3 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 1814244645937818800145180618277621063744746418832727881544023459476711562186149407267644527726483574863708255774001466397875800682451292391088270676796080507402732270617690336080977788452353882465173034985526133606486806597871662302474165653676161 (-13069210141651614087/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_5_4 : ReplayLeaf 20 4 := (decodeReplayLeaf 13 47026680927235162212079230913712474037044451881701111069878153272451030343957761494358616445300951102692819452599337330032881199072938000462466151483368940409082320509010884090419745526195229976658179 (-133475773806582237513/31250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p0_5 : ChartTree 20 4 :=
  .split 1 false
    (.leaf leaf_Hlawka330_advB1Span2Cap64p0_5_0)
    (.split 0 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p0_5_1)
      (.split 0 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p0_5_2)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_5_3)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_5_4))))

private theorem support_Hlawka330_advB1Span2Cap64p0_5 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p0_5.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p0_5_0_valid : leaf_Hlawka330_advB1Span2Cap64p0_5_0.Valid model_Hlawka330_advB1Span2Cap64p0_5 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_5) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p0_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_5_1_valid : leaf_Hlawka330_advB1Span2Cap64p0_5_1.Valid model_Hlawka330_advB1Span2Cap64p0_5 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_5) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p0_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_5_2_valid : leaf_Hlawka330_advB1Span2Cap64p0_5_2.Valid model_Hlawka330_advB1Span2Cap64p0_5 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p0_5_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_5_3_valid : leaf_Hlawka330_advB1Span2Cap64p0_5_3.Valid model_Hlawka330_advB1Span2Cap64p0_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p0_5_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_5_4_valid : leaf_Hlawka330_advB1Span2Cap64p0_5_4.Valid model_Hlawka330_advB1Span2Cap64p0_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p0_5_4 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p0_5 : tree_Hlawka330_advB1Span2Cap64p0_5.Valid model_Hlawka330_advB1Span2Cap64p0_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB1Span2Cap64p0_5_0_valid,⟨leaf_Hlawka330_advB1Span2Cap64p0_5_1_valid,⟨leaf_Hlawka330_advB1Span2Cap64p0_5_2_valid,⟨leaf_Hlawka330_advB1Span2Cap64p0_5_3_valid,leaf_Hlawka330_advB1Span2Cap64p0_5_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_5 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p0_5.orders model_Hlawka330_advB1Span2Cap64p0_5.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p0_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p0_5.orders model_Hlawka330_advB1Span2Cap64p0_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p0_5.orders model_Hlawka330_advB1Span2Cap64p0_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p0_5.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p0_5_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_4_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p0_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p0_5.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p0_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p0_5.signs i (model_Hlawka330_advB1Span2Cap64p0_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p0_5 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p0_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p0_5 valid_Hlawka330_advB1Span2Cap64p0_5

private def model_Hlawka330_advB1Span2Cap64p0_6 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 31781676444029959320516558 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p0_6_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 16832065185317468412135099942038740166802195886127692433300099301871008753978961660130532032268580168082119135169317415216138629324963274889944746392390707994938915843844909694831783936 (-13379859719985793197/3125000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p0_6 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p0_6_0

private theorem support_Hlawka330_advB1Span2Cap64p0_6 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p0_6.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p0_6_0_valid : leaf_Hlawka330_advB1Span2Cap64p0_6_0.Valid model_Hlawka330_advB1Span2Cap64p0_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p0_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p0_6 : tree_Hlawka330_advB1Span2Cap64p0_6.Valid model_Hlawka330_advB1Span2Cap64p0_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p0_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_6 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p0_6.orders model_Hlawka330_advB1Span2Cap64p0_6.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p0_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p0_6.orders model_Hlawka330_advB1Span2Cap64p0_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p0_6.orders model_Hlawka330_advB1Span2Cap64p0_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p0_6.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p0_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p0_6.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p0_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p0_6.signs i (model_Hlawka330_advB1Span2Cap64p0_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p0_6 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p0_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p0_6 valid_Hlawka330_advB1Span2Cap64p0_6

private def model_Hlawka330_advB1Span2Cap64p0_7 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 187416624298233648191270510107839899161184788151501181559395778417876225681050 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p0_7_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 11 2024821354935790982994969900085869068392359834855274773731130804984085671796125643620335605116636263536338145043696471864589419969091346699526622370714577856747013726208 (-5340042327693643803/1250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p0_7 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p0_7_0

private theorem support_Hlawka330_advB1Span2Cap64p0_7 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p0_7.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p0_7_0_valid : leaf_Hlawka330_advB1Span2Cap64p0_7_0.Valid model_Hlawka330_advB1Span2Cap64p0_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p0_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p0_7 : tree_Hlawka330_advB1Span2Cap64p0_7.Valid model_Hlawka330_advB1Span2Cap64p0_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p0_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_7 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p0_7.orders model_Hlawka330_advB1Span2Cap64p0_7.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p0_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p0_7.orders model_Hlawka330_advB1Span2Cap64p0_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p0_7.orders model_Hlawka330_advB1Span2Cap64p0_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p0_7.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p0_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p0_7.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p0_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p0_7.signs i (model_Hlawka330_advB1Span2Cap64p0_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p0_7 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p0_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p0_7 valid_Hlawka330_advB1Span2Cap64p0_7

private def model_Hlawka330_advB1Span2Cap64p0_8 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2866081434919835931205403558983447078880739662193214 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p0_8_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 11 1569322852683949468473605182488446960161181847682839374109601352817390284995299343772292216581151141322306614078276870772636983200308668581697645658437489642088124956672 (-5167177862135854353/1250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p0_8 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p0_8_0

private theorem support_Hlawka330_advB1Span2Cap64p0_8 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p0_8.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p0_8_0_valid : leaf_Hlawka330_advB1Span2Cap64p0_8_0.Valid model_Hlawka330_advB1Span2Cap64p0_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_8) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p0_8_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p0_8 : tree_Hlawka330_advB1Span2Cap64p0_8.Valid model_Hlawka330_advB1Span2Cap64p0_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p0_8_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_8 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p0_8.orders model_Hlawka330_advB1Span2Cap64p0_8.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p0_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p0_8.orders model_Hlawka330_advB1Span2Cap64p0_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p0_8.orders model_Hlawka330_advB1Span2Cap64p0_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p0_8.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p0_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p0_8.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p0_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p0_8.signs i (model_Hlawka330_advB1Span2Cap64p0_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p0_8 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p0_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p0_8 valid_Hlawka330_advB1Span2Cap64p0_8
private def cap_Hlawka330_advB1Span2Cap64p0_9_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p0_9_6_valid : cap_Hlawka330_advB1Span2Cap64p0_9_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p0_9_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p0_9 : ChartReplay 128 87 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 98742737081563983335757391162849403898159888408720921484638667122321004669382255267342932024093250972496819531731437490124305008536100604930158250252977570984437175223347507124525602685765138738465009043095174491632510584591149463137005825867849827646117828766000765530108318969904461094473465683865878957938414309672609024759908099697379014824437841667175065361326651891977813365750933173573776640523204674380692179749640422522059279051257662258596408412113764898094797754764349095315515946959165819766334907064649428029708817478288760053977378934982202262286505076696337949284970965833769262347152674735428876972437164709380475463629220172278382188525325504625842573020379568883574079935755131022606684252201994548962967198373724140041643519772185318536306432048868527776829742250941469116048604830613190239040664179611663416118713643031565568457388108853421578332807531060343005571995888646151002293123493613326098306886520287149904447674936958299894719606536949843456114777252641177329170753051840608545755218596313852212197890360401874916000126881376013291076701524339022657610144150062966256174227075481914687870546426251197441042998651920162643596737154711939332228785034492339160580555441676375000532279153816251740037583888704633138418042250927765533241867228109162948116722417815286324810717303446826287826010277928481877873918263303717016440497491154959159576767963095388609228362016850918602494688983799244952390381245511404530930250157525935703296624078856699217265141409047660411449786468141851263325464821666651372750944139904193450281804785823423346974664466352641041538310738655703099201674681399304077412825087406004153669717482881577418242026350145657224788146650013245463137440359754306057702347252426380957142415681256585316863374108033416045843160414826698102891442267357978743355268806074950647738817871050374516228881577878725197403075608246789226749556983307376270046259434391986556600022782165223165218079630239845367025909468428165148438415854621157759981033315698523591918624157368818490569012738849702465952784883230266983913618763596054850448466105395510516531958278093280219197133090492030321655446398330193627500419186374525268661892111169109376993637062265856261293137540128360627543207167120139812962590338875463413615 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p0_4_0,cap_Hlawka330_advB1Span2Cap64p0_4_2,cap_Hlawka330_advB1Span2Cap64p0_4_1,cap_Hlawka330_advB1Span2Cap64p0_5_0,cap_Hlawka330_advB1Span2Cap64p0_4_4,cap_Hlawka330_advB1Span2Cap64p0_4_3,cap_Hlawka330_advB1Span2Cap64p0_9_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p0_9_0 : ReplayLeaf 87 7 := (decodeReplayLeaf 12 7576282935075149641174055377902864358128614328716821511882805058400839881971438183674901404664666834179670699058984464002707314686072775883283771699504533734120016155213202674506268928 (-531160188943876645641/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_1 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 518940151430377205316548714390118895142823038561971706903004806036884585525979553941317120817926976840659092378743637383417163677543427891218498804872413205840758298764296272928028173437884675787043664535103307167254476439609238335071048595669248 (-1043404584327844377/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_2 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 269356735864723094495955218361894079621537522686743551719467224677359855008775516957239873379693947266645947744625555976633901458264990823538835405392404068584401456058832463108358707557172502888428565388442745267760844005392645875558656047055106 (-2151896880554841489927/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_3 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 817290377067142346474107023153638324158118988290146018878603735089838674825260264136837440362195022168915806144190077604458710033119882280093008871143364133694688978255472383269699210771374521840266160654588761935608765869551590040398751672566018 (-6404208668734069791/1562500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_4 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 587992572128329551535654552210480587449221845968594284890149723254351676728693334311392303577862216315388547872493397550984265686101288729732090658856863172884511586569670523892278684520881124257720116547951167882266157181610739453836401969754241 (-537085714611769441173/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_5 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 2875409914230341708457798163964036657402185038996122922020642750014975734192504094167333173007397251119439935439038087438995112944638147728488628863933379274157391983977120349259382876138244231918562861102700227739754569319284048479212006699172100 (-531796200111785169/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_6 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 1918866651938437975803091977336819031255515817197536536595230365819607332516823916731001164814985283674687820571183402900047042246584952773145385099350206993513765096719832288561348006155558922710831869230144188117964952312441203570040273954668804 (-20808132621478881/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_7 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 1623590094438985096168926090047220956445996987472475044703057971521129612831947495283522752788307558037665221198260060678693208141376439520826702724254365029031500362975739579736342044505454081951721872665810550284740989046498072250208618698768644 (-8323192202214801/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_8 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 1779876918142813566951086910877944024364343792540380849580931650165793230303628386830248847697349830661920455260799993100458575059627127175455321297436872751439911395532376924092438374638703752865424114149812263526503182359017522100801248355156228 (-1052678487495170811/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_9 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 1511168569259474136244161530321151420603217017282636224783574773275792771950207300267954675434884152314542907028210778494745050290484145346132694588308164805817637924466410670279684608099955141861935315128549302490366870652670995898169830378750212 (-260440843459346587101/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_10 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 314950847365422158048496794102341371478447489883108358950971339334653900539497629932644768790189768600541308414252905256804973489181747179497199987419538787956274404834948843976119805031488543210567250292688610963272919976730512157734401138389248 (-430375881963122346573/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_11 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 679000315942205276495352988285350399505405300086020113508715717116377496205332902164202731569377627056563080100238093546177426798865221887660222186804903279206925667522893025479049440513417064022397148124931394927233330847193567901981791564554370 (-1024678378687982662077/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_12 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 2884720780555534611320629702152532355855157706988926199096779818031616544163988085208375003154358778283407835234818659087761740003905393071931478607103759065542413174462719576982890306982730430126424449717823810151981735156109072865704138508861696 (-1063483332888095337/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_13 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 2302098695692047968738832707145226780090078304510727917098717939684133393021488716990043906494600511534526168552744456129484568412348483534923590126523715930791412874820849644865655784679252390087223446013118338245273194785899822913805664641351936 (-1040429492082370797/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_14 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 1575128033465000913715114015877374327529692308266634295300977001423198837309275369089293669004161041611644429263213940700650171496374246910292484114263792964319207694562268097125231958637194287538376818970096463071668806326885990397351362141962370 (-8325477506473287/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_15 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 1617531109355595741770172576048442883897888166605487603413618417394079866371385986295514485350154513913101360991219400938120647756059141915490241414973753739495217753118202137857049197428489223883027424840276541939094148255531214158400517338300675 (-1055050136969412327/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_16 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 1553220454374293768921794951573438132335921661644190555101258624970873173562250111361517770048767137551380345984676076441232083803287394500378080170626216327427541806399113111540064930152165811181596581207123670725965180112805737155308324187291776 (-52145961556014073071/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_17 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 910496351654701958124068722714559826153232150496303588020717981848708907185371166419952721518123867923721539968953478188737953790462733550285966451735242886823927492094057000650744677096288550155860550774561727315713939705065041998920569569411333 (-537694231366249085283/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_18 : ReplayLeaf 87 7 := (decodeReplayLeaf 16 1286339427961808201878829829301976607602161549547812371079960118084003242929721427267778263353659915091735985366009778253756019639497177405051144526015327529089172949650558590647495065608796193841288501736481112866351848541158895844491332118286464 (-2124862864567484238603/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_9_19 : ReplayLeaf 87 7 := (decodeReplayLeaf 12 4091955809574030159157109578326041805270438569033741073872918665595485123848079142064670458256867388743285027275052909204494275997008299668052269898870009076469234653861089195158143236 (-261830918555674236963/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p0_9 : ChartTree 87 7 :=
  .split 1 false
    (.split 0 true
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_1))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_2)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_4)
        (.split 2 false
          (.split 1 true
            (.split 2 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_5)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_6))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_7))
          (.split 2 true
            (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_8)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_9)))))
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_10)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_11))
        (.split 2 false
          (.split 0 true
            (.split 2 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_12)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_13))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_14))
          (.split 2 true
            (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_15)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_16))))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_17)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_18)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_9_19))))

private theorem support_Hlawka330_advB1Span2Cap64p0_9 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p0_9.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_0_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_0.Valid model_Hlawka330_advB1Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p0_9_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_1_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_1.Valid model_Hlawka330_advB1Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p0_9_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_2_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_2.Valid model_Hlawka330_advB1Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p0_9_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_3_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_3.Valid model_Hlawka330_advB1Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p0_9_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_4_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_4.Valid model_Hlawka330_advB1Span2Cap64p0_9 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p0_9_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_5_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_5.Valid model_Hlawka330_advB1Span2Cap64p0_9 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p0_9_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_6_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_6.Valid model_Hlawka330_advB1Span2Cap64p0_9 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p0_9_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_7_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_7.Valid model_Hlawka330_advB1Span2Cap64p0_9 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p0_9_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_8_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_8.Valid model_Hlawka330_advB1Span2Cap64p0_9 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p0_9_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_9_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_9.Valid model_Hlawka330_advB1Span2Cap64p0_9 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p0_9_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_10_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_10.Valid model_Hlawka330_advB1Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p0_9_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_11_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_11.Valid model_Hlawka330_advB1Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p0_9_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_12_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_12.Valid model_Hlawka330_advB1Span2Cap64p0_9 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p0_9_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_13_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_13.Valid model_Hlawka330_advB1Span2Cap64p0_9 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p0_9_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_14_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_14.Valid model_Hlawka330_advB1Span2Cap64p0_9 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p0_9_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_15_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_15.Valid model_Hlawka330_advB1Span2Cap64p0_9 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p0_9_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_16_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_16.Valid model_Hlawka330_advB1Span2Cap64p0_9 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p0_9_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_17_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_17.Valid model_Hlawka330_advB1Span2Cap64p0_9 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p0_9_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_18_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_18.Valid model_Hlawka330_advB1Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p0_9_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_9_19_valid : leaf_Hlawka330_advB1Span2Cap64p0_9_19.Valid model_Hlawka330_advB1Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p0_9_19 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p0_9 : tree_Hlawka330_advB1Span2Cap64p0_9.Valid model_Hlawka330_advB1Span2Cap64p0_9 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p0_9_0_valid,leaf_Hlawka330_advB1Span2Cap64p0_9_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p0_9_2_valid,leaf_Hlawka330_advB1Span2Cap64p0_9_3_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p0_9_4_valid,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p0_9_5_valid,leaf_Hlawka330_advB1Span2Cap64p0_9_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p0_9_7_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p0_9_8_valid,leaf_Hlawka330_advB1Span2Cap64p0_9_9_valid⟩⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p0_9_10_valid,leaf_Hlawka330_advB1Span2Cap64p0_9_11_valid⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p0_9_12_valid,leaf_Hlawka330_advB1Span2Cap64p0_9_13_valid⟩,leaf_Hlawka330_advB1Span2Cap64p0_9_14_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p0_9_15_valid,leaf_Hlawka330_advB1Span2Cap64p0_9_16_valid⟩⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p0_9_17_valid,⟨leaf_Hlawka330_advB1Span2Cap64p0_9_18_valid,leaf_Hlawka330_advB1Span2Cap64p0_9_19_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_9 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p0_9.orders model_Hlawka330_advB1Span2Cap64p0_9.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p0_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p0_9.orders model_Hlawka330_advB1Span2Cap64p0_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p0_9.orders model_Hlawka330_advB1Span2Cap64p0_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p0_9.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_5_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_9_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p0_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p0_9.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p0_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p0_9.signs i (model_Hlawka330_advB1Span2Cap64p0_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p0_9 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p0_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p0_9 valid_Hlawka330_advB1Span2Cap64p0_9
private def model_Hlawka330_advB1Span2Cap64p0_10 : ChartReplay 128 61 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 8217167736039583295584984237072498702232917826804337589634987197093671768764952880833538219423620722092886899879055342067435594891105177172561750592238106762644461678140640398028656777032045269433456647894883939680294805016035586737515456368218870798905897919934340712726210102933245326174662595712279044936060515669623343094400046950368700648504624649402680376943424647109732905149927992621336861067656382628057176226353186927256335121782960007535997425715013305182768419053237209530282351143605174850478708941495679741502819350412571831515995166423946275579169256405685024118908669547486070009168646091001322128304672630670649726434384923289295237194521386983301152843968269167754761829001111670202206992222103290047769512686597264263159024970516562498798269056732548328206083575153457265791588350458446259089424729792950094671807724173276531767183071445430531943329076055784979055479777718935325625952297180360721631025033750087799454403754275593344670743550069974146482695056431009680123230454972278648495177453443881147529730635671755418265230331247909865007631281481677645274863758163442823763834949494987620897906325085602331273418656613670942207303609457789382822962978352642523780259861704107660875095358686222380017910312172603099806899505714173931787625601581310380337041206686874258075550384917885212111135023958833384918004482032164969584952489402196473022102569895029064664358207611629491929821261777489807552990086709098362662900151660380979838079587404532368486514669122761502157956493926160793658759506765354185566409809377328216628295950097255929340570856068511 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p0_4_0,cap_Hlawka330_advB1Span2Cap64p0_4_2,cap_Hlawka330_advB1Span2Cap64p0_4_1,cap_Hlawka330_advB1Span2Cap64p0_5_0,cap_Hlawka330_advB1Span2Cap64p0_4_4,cap_Hlawka330_advB1Span2Cap64p0_4_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p0_10_0 : ReplayLeaf 61 6 := (decodeReplayLeaf 12 4681472577540587842466095011609078173292226182036553035473862152642878612767642070139630029331376199765902144720954588438269041082505502156665813160389181192484269192280439820831424768 (-1053699641775459882099/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_10_1 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 1132520941710057259846438595691198655991807242058209752178284556319260956076880304903834581054900436120604889681893075819510702233263153898359128469946266446169764685955147169925245971521581129245779123146943061698261026471805112610055075066806528 (-2079544152725906402001/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_10_2 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 286544897505902466823178681488042851161426725067822641974892573799461935340510866258022840388494351727641852985580552809063120939908111664038150546925165509929334690646267728158947708506767530624638972832881968946929235103110701020392582401229058 (-2144957139548907033939/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_10_3 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 325277439826648551565597856769488455440174340395198968929494770292693867697095805058010011108196720970200354495514196474584363663605883044138544679322563567685955454282094170586010906678392630267539107211241238215625607057061144543730768087089410 (-1025389105318463674317/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_10_4 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 711631182259032591341083241531631610526312282559076662295570791453325466660437951721901898597579478667291401056943702035476349316443253726914426664310609319977960641380957539456549459333062448214123340137462318753220201760407498925152285303496833 (-268531276222113311499/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_10_5 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 2171288636038782253876989177345612856690727900809488173379937995635584503012918876473175639932181890396182272494319798901919447592641864226114056400831136798328831183369929837142376468853157695664912642128390911951673616942905016887182586693550340 (-26731602160203423243/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_10_6 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 716341379094852194293941725074564860845728696686379531507215622044201789539364228577050246674618642724879484005947958655484328624862202996485465487695953125443393601095642687414852733402676257996056859713828170137562750901394311433286348542140676 (-208711185985101398607/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_10_7 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 308067789467081558260601075811152151751785566680660248110124825324783630913400816099921997157768012929465746457382703981231632505971209875920686123511291841199019052556331170049062432642526735426729084350951064990122478495328446508511870951031040 (-268052034402750853617/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_10_8 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 513288722682266159131498798401615456212360492874503826681007907911421007956506904876156661117805515377677907779716186161238513174730731192503985776858484885712506769415444415994253389088883372761463407912194560517222119447459887377926543286648962 (-1025550827213891872983/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_10_9 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 2563633120594344976534514020225657979986755710389226218897796743252148194887002663636199089060846703759085946288808628018049196113844409183671162518020027451312801309099284385439558782216642719621259473225624254919336495669342380740391836672590080 (-214378125785209814529/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_10_10 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 580823883580492846515750321933417696749677128120092182199263873639800194540937108284840751005226307767371017993623237789768724737872989461132141189928162170743023184363345327987662060581397407781856084980705887215807220412729152569019699955265666 (-521813157604018825707/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_10_11 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 883727138869140696708358269422025965631551478849549574059519417029739512460907210808717380005294968419483865247532364466776911607626942781120918311578351368163961585214424568901217157356876940031749659737446495647253271610139169740909209964773634 (-86068302939674370933/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_10_12 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 1711968114013962825272307939916025191824392167056181021890036889644309743134851843780746340989685256679633103716677296690802632397145842403002458766044865387356521408354374580495724633220516568338645066962036806256337954620345042014754370947072260 (-2126446403227280284527/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p0_10_13 : ReplayLeaf 61 6 := (decodeReplayLeaf 12 3694156335369916479646328129272053310040213624575979549041713207379047013335654146044646230681558134567815216932769625674187100829305373868673538702952134014809883012792492339096977668 (-13109723972480336307/3125000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p0_10 : ChartTree 61 6 :=
  .split 1 false
    (.split 0 true
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_10_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_10_1))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_10_2)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_10_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p0_10_4)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_10_5)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_10_6))))
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_10_7)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_10_8))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_10_9)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_10_10)))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p0_10_11)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_10_12)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p0_10_13))))

private theorem support_Hlawka330_advB1Span2Cap64p0_10 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p0_10.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p0_10_0_valid : leaf_Hlawka330_advB1Span2Cap64p0_10_0.Valid model_Hlawka330_advB1Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p0_10_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_10_1_valid : leaf_Hlawka330_advB1Span2Cap64p0_10_1.Valid model_Hlawka330_advB1Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p0_10_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_10_2_valid : leaf_Hlawka330_advB1Span2Cap64p0_10_2.Valid model_Hlawka330_advB1Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p0_10_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_10_3_valid : leaf_Hlawka330_advB1Span2Cap64p0_10_3.Valid model_Hlawka330_advB1Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p0_10_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_10_4_valid : leaf_Hlawka330_advB1Span2Cap64p0_10_4.Valid model_Hlawka330_advB1Span2Cap64p0_10 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p0_10_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_10_5_valid : leaf_Hlawka330_advB1Span2Cap64p0_10_5.Valid model_Hlawka330_advB1Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p0_10_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_10_6_valid : leaf_Hlawka330_advB1Span2Cap64p0_10_6.Valid model_Hlawka330_advB1Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p0_10_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_10_7_valid : leaf_Hlawka330_advB1Span2Cap64p0_10_7.Valid model_Hlawka330_advB1Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p0_10_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_10_8_valid : leaf_Hlawka330_advB1Span2Cap64p0_10_8.Valid model_Hlawka330_advB1Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p0_10_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_10_9_valid : leaf_Hlawka330_advB1Span2Cap64p0_10_9.Valid model_Hlawka330_advB1Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p0_10_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_10_10_valid : leaf_Hlawka330_advB1Span2Cap64p0_10_10.Valid model_Hlawka330_advB1Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p0_10_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_10_11_valid : leaf_Hlawka330_advB1Span2Cap64p0_10_11.Valid model_Hlawka330_advB1Span2Cap64p0_10 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p0_10_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_10_12_valid : leaf_Hlawka330_advB1Span2Cap64p0_10_12.Valid model_Hlawka330_advB1Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p0_10_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p0_10_13_valid : leaf_Hlawka330_advB1Span2Cap64p0_10_13.Valid model_Hlawka330_advB1Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p0_10_13 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p0_10 : tree_Hlawka330_advB1Span2Cap64p0_10.Valid model_Hlawka330_advB1Span2Cap64p0_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p0_10_0_valid,leaf_Hlawka330_advB1Span2Cap64p0_10_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p0_10_2_valid,leaf_Hlawka330_advB1Span2Cap64p0_10_3_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p0_10_4_valid,⟨leaf_Hlawka330_advB1Span2Cap64p0_10_5_valid,leaf_Hlawka330_advB1Span2Cap64p0_10_6_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p0_10_7_valid,leaf_Hlawka330_advB1Span2Cap64p0_10_8_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p0_10_9_valid,leaf_Hlawka330_advB1Span2Cap64p0_10_10_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p0_10_11_valid,⟨leaf_Hlawka330_advB1Span2Cap64p0_10_12_valid,leaf_Hlawka330_advB1Span2Cap64p0_10_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_10 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p0_10.orders model_Hlawka330_advB1Span2Cap64p0_10.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p0_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p0_10.orders model_Hlawka330_advB1Span2Cap64p0_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p0_10.orders model_Hlawka330_advB1Span2Cap64p0_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p0_10.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_5_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p0_4_3_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p0_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p0_10.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p0_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p0_10.signs i (model_Hlawka330_advB1Span2Cap64p0_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p0_10 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p0_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p0_10 valid_Hlawka330_advB1Span2Cap64p0_10
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 11) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 11 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 11 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![true,true,false]],![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,true,true]],![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,true,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p0_10 p ha hb X h

#print axioms solution
