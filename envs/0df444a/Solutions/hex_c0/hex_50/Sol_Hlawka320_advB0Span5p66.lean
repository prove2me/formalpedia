-- Prove2me | solution 1 for Hlawka320.advB0Span5p66
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:41:07.453366+00:00
-- url     : https://prove2.me/submissions/5a57dd15-0fd8-4040-b9c0-d92959efa1d0

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226475851839, 10226475851842), (10454505610640, 10454505610643), (10684076151220, 10684076151223),
  (10915174654182, 10915174654185), (11147788594375, 11147788594378), (11381905729965, 11381905729968), (11617514092054, 11617514092057),
  (11854601974822, 11854601974825), (12093157926166, 12093157926169), (12333170738780, 12333170738783), (12574629441684, 12574629441687),
  (12817523292139, 12817523292142), (13061841767953, 13061841767956), (13307574560137, 13307574560140), (13554711565900, 13554711565903),
  (13803242881960, 13803242881963), (14053158798148, 14053158798151), (14304449791305, 14304449791308), (14557106519430, 14557106519433),
  (14811119816092, 14811119816095), (15066480685071, 15066480685074), (15323180295226, 15323180295229), (15581209975580, 15581209975583),
  (15840561210599, 15840561210602), (16101225635668, 16101225635671), (16363195032746, 16363195032749), (16626461326191, 16626461326194),
  (16891016578756, 16891016578759), (17156852987731, 17156852987734), (17423962881236, 17423962881239), (17692338714660, 17692338714663),
  (17961973067225, 17961973067228), (18232858638681, 18232858638684), (18504988246130, 18504988246133), (18778354820949, 18778354820952),
  (19052951405840, 19052951405843), (19328771151976, 19328771151979), (19605807316250, 19605807316253), (19884053258622, 19884053258625),
  (20163502439554, 20163502439557), (20444148417536, 20444148417539), (20725984846694, 20725984846697), (21009005474483, 21009005474486),
  (21293204139446, 21293204139449), (21578574769061, 21578574769064), (21865111377648, 21865111377651), (22152808064349, 22152808064352),
  (22441659011168, 22441659011171), (22731658481081, 22731658481084), (23022800816196, 23022800816199), (23315080435982, 23315080435985),
  (23608491835537, 23608491835540), (23903029583930, 23903029583933), (24198688322572, 24198688322575), (24495462763653, 24495462763656),
  (24793347688615, 24793347688618), (25092337946677, 25092337946680), (25392428453399, 25392428453402), (25693614189292, 25693614189295),
  (25995890198462, 25995890198465), (26299251587302, 26299251587305), (26603693523212, 26603693523215), (26909211233362, 26909211233365),
  (27215800003486, 27215800003489)
]

def supportGridAdverse375BLower320B0Span5N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B0Span5N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span5N64 : supportGridAdverse375BLower320B0Span5N64.Valid (13/9:ℚ) (13/9:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (16/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (75580566273/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1677567971093/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (388080566273/312500000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(388080566273/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(16/5:ℚ)) ⟨388080566273, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14096146091829/10000000000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14096146091829/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(16/5:ℚ)) ⟨14096146091829, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (16/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58151/50000:ℚ),(2309949/1000000:ℚ),(709413/1000000:ℚ),(75580566273/312500000000:ℚ),(1677567971093/10000000000000:ℚ)⟩
private def cap_adv320B0Span5p66_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p66_0_0_valid : cap_adv320B0Span5p66_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p66_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p66_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p66_0_1_valid : cap_adv320B0Span5p66_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p66_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p66_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p66_0_2_valid : cap_adv320B0Span5p66_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p66_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p66_0 : ChartReplay 64 11 3 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 337813813803814524892827190715208173674845861170260980331910573418358035611383080344769999821736101904191453464315308680281884319393859567829789362081012652701492967750053015803377490805671164225654691427578476445284365169531694526302774184807929095985154762364826882185601553329329647 j.val
  caps := ![cap_adv320B0Span5p66_0_0,cap_adv320B0Span5p66_0_1,cap_adv320B0Span5p66_0_2]
  extra := asRow 0 0

private def leaf_adv320B0Span5p66_0_0 : ReplayLeaf 11 3 := (decodeReplayLeaf 16 3453403407294016443230286263362930324028282417400780366748049107724041994244733162669216911453114750029783494362111265368260366553290692951888861222889037050593872999106197506915708445913518247177372132475880640036335768022631867889435415632658560 (-994379170288001151/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p66_0_1 : ReplayLeaf 11 3 := (decodeReplayLeaf 16 3315879542702507914207333351176182644877025168350869628310449818791568147563888128968404638409845531854084110231973896063519208823164887385539810875784757817059999645181782377213256486577285254529014778234711300485455591593347840502317096571060352 (-954780301847794717401/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p66_0 : ChartTree 11 3 :=
  .split 1 true
    (.leaf leaf_adv320B0Span5p66_0_0)
    (.leaf leaf_adv320B0Span5p66_0_1)

private theorem support_adv320B0Span5p66_0 : ∀ j, ((model_adv320B0Span5p66_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p66_0_0_valid : leaf_adv320B0Span5p66_0_0.Valid model_adv320B0Span5p66_0 ((tailRatioRanges (1:ℚ)).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p66_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true false) leaf_adv320B0Span5p66_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p66_0_1_valid : leaf_adv320B0Span5p66_0_1.Valid model_adv320B0Span5p66_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p66_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span5p66_0_1 (by decide +kernel)

private theorem valid_adv320B0Span5p66_0 : tree_adv320B0Span5p66_0.Valid model_adv320B0Span5p66_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B0Span5p66_0_0_valid,leaf_adv320B0Span5p66_0_1_valid⟩

theorem middlePrimal_replay_adv320B0Span5p66_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p66_0.orders model_adv320B0Span5p66_0.signs := by
    simpa only [model_adv320B0Span5p66_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p66_0.orders model_adv320B0Span5p66_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p66_0.orders model_adv320B0Span5p66_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p66_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p66_0_0_valid
    · exact cap_adv320B0Span5p66_0_1_valid
    · exact cap_adv320B0Span5p66_0_2_valid
  have hExtra : model_adv320B0Span5p66_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p66_0.extra.bound := by
    simp only [model_adv320B0Span5p66_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p66_0.signs i (model_adv320B0Span5p66_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p66_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p66_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p66_0 valid_adv320B0Span5p66_0
private def cap_adv320B0Span5p66_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p66_1_1_valid : cap_adv320B0Span5p66_1_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p66_1_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p66_1_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p66_1_2_valid : cap_adv320B0Span5p66_1_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p66_1_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p66_1_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p66_1_3_valid : cap_adv320B0Span5p66_1_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p66_1_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p66_1_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p66_1_4_valid : cap_adv320B0Span5p66_1_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p66_1_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p66_1 : ChartReplay 64 16 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 306393533411658628103453898093620981049399211277166524792608379675688101463541880990265687633795025092416932325116075371418105210863278345997047712571157789986406565846398234833585617937444590429680565924698813107924120947650358815715926053603364627612033108401143045301282303429952155151838145760889171722495163578709375994732186624152105098379250354900421881133034625568362441272359224084808226591296364071592688 j.val
  caps := ![cap_adv320B0Span5p66_0_0,cap_adv320B0Span5p66_1_1,cap_adv320B0Span5p66_1_2,cap_adv320B0Span5p66_1_3,cap_adv320B0Span5p66_1_4]
  extra := asRow 0 0

private def leaf_adv320B0Span5p66_1_0 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 3452674015074626490746187148528581322645108327854833306763430565475014715521541294337395523342039877911948565515148159659812312004980682949653728232953426587400633592162946688755265870375614475239889453238248269602388663784569455267295844505956480 (-7766946611720607/1953125000000000:ℚ) true)
private def leaf_adv320B0Span5p66_1_1 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 3343958343103913545202911939902817262098375020127111363401198853917079036416664418019199022614361009593037854791936508430387775076302232165028040961085068892551174540089324687147889557127473010875805543795925355307344207719472094882381359499387008 (-1925730738326581978551/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p66_1_2 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 3180791144335676925921855309862601633182819078002218588935556192662866350037916920995254145939362903415562883491029232161658673471231093789216463978747146517722669268813306568662776180541750708747154250819495466795591521934370705144005198520275072 (-183176542462776703911/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p66_1_3 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 2263225942739692329311990915139949370867804653920880339333945543193169014883199631278898377073964823178261840777956272916403392037264486309369931054040023541793601094344627531910961147342942783558725609221915210690274941623586365207029794427777152 (-981928866307664967/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p66_1 : ChartTree 16 5 :=
  .split 2 false
    (.leaf leaf_adv320B0Span5p66_1_0)
    (.split 1 false
      (.leaf leaf_adv320B0Span5p66_1_1)
      (.split 1 true
        (.leaf leaf_adv320B0Span5p66_1_2)
        (.leaf leaf_adv320B0Span5p66_1_3)))

private theorem support_adv320B0Span5p66_1 : ∀ j, ((model_adv320B0Span5p66_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p66_1_0_valid : leaf_adv320B0Span5p66_1_0.Valid model_adv320B0Span5p66_1 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p66_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv320B0Span5p66_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p66_1_1_valid : leaf_adv320B0Span5p66_1_1.Valid model_adv320B0Span5p66_1 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p66_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span5p66_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p66_1_2_valid : leaf_adv320B0Span5p66_1_2.Valid model_adv320B0Span5p66_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p66_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p66_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p66_1_3_valid : leaf_adv320B0Span5p66_1_3.Valid model_adv320B0Span5p66_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p66_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true) leaf_adv320B0Span5p66_1_3 (by decide +kernel)

private theorem valid_adv320B0Span5p66_1 : tree_adv320B0Span5p66_1.Valid model_adv320B0Span5p66_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B0Span5p66_1_0_valid,⟨leaf_adv320B0Span5p66_1_1_valid,⟨leaf_adv320B0Span5p66_1_2_valid,leaf_adv320B0Span5p66_1_3_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p66_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p66_1.orders model_adv320B0Span5p66_1.signs := by
    simpa only [model_adv320B0Span5p66_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p66_1.orders model_adv320B0Span5p66_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p66_1.orders model_adv320B0Span5p66_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p66_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p66_0_0_valid
    · exact cap_adv320B0Span5p66_1_1_valid
    · exact cap_adv320B0Span5p66_1_2_valid
    · exact cap_adv320B0Span5p66_1_3_valid
    · exact cap_adv320B0Span5p66_1_4_valid
  have hExtra : model_adv320B0Span5p66_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p66_1.extra.bound := by
    simp only [model_adv320B0Span5p66_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p66_1.signs i (model_adv320B0Span5p66_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p66_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p66_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p66_1 valid_adv320B0Span5p66_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p66_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p66_1 p ha hb X h

#print axioms solution
