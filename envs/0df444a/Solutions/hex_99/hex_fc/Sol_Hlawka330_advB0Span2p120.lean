-- Prove2me | solution 1 for Hlawka330.advB0Span2p120
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:39:24.57139+00:00
-- url     : https://prove2.me/submissions/f2dc0360-c290-412f-aadf-9b290d16f87f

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
private def cap_adv330B0Span2p120_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p120_0_0_valid : cap_adv330B0Span2p120_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p120_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p120_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p120_0_1_valid : cap_adv330B0Span2p120_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p120_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p120_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p120_0_2_valid : cap_adv330B0Span2p120_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p120_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p120_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p120_0_3_valid : cap_adv330B0Span2p120_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p120_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p120_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p120_0_4_valid : cap_adv330B0Span2p120_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p120_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p120_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p120_0_5_valid : cap_adv330B0Span2p120_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p120_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p120_0 : ChartReplay 64 21 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 630887859987139682530500483173434497668198978754670765393350098796788357622844107975386704470311568043586206884261532590607010885867504478715899425316025391442428599046603469294325840254504061701215643574668413901702268994159659225024554756024276842214766615596010036258393792624565372700701383855858479856328542463965815189715355709030148591749587626128632145287054661335428964870462109928815403573646807550702340160217765832535264601590965169206111159856011782379426677955084879359029606182535778686032248570777075998827768252002058225756173 j.val
  caps := ![cap_adv330B0Span2p120_0_0,cap_adv330B0Span2p120_0_1,cap_adv330B0Span2p120_0_2,cap_adv330B0Span2p120_0_3,cap_adv330B0Span2p120_0_4,cap_adv330B0Span2p120_0_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p120_0_0 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3641582484481574471786974288442808183108731160048142356252512202334628607368493565402118447076308883728504934351183637687314033122247225822148350080026943222993199669153085567373704890436587230685967753181717836815511836618561699569023846503256192 (-2097127578978951459/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p120_0_1 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3326439880325924444421845163134314379148622668673551478812734155061431791552217323216803298170309754861169740881415328642498103229785131469988238805767672273135578766228242500642953770772717310046379414323374659704993241874470294361503697067028610 (-383128423957237611/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p120_0_2 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3507694250571867788955537933430697771845978671121822171704282121439276545586293828487883199111596005126105525570345487076896816134030037263423589688294251159408802555982109929550639854516537455801781593648785476939798976976008786128385531658969216 (-2020023539667560386659/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p120_0_3 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3405727416662102497654089286672347785177083313646593136859616821972206273882435065611930158589630229299060108430276410778248088974206807784528656346915176826776566802483958820791749086441713838899927975326449086410091833876731748630844523645079808 (-980651279056709468583/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p120_0_4 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3497448820348816378275357456690569921212198327162123631889350535975277995712656727397318810736164511360865913296574748448011870312058968430850953034085671213373761074140717475720357283287238341716213830687864974246298120259754643992392850896904322 (-40282467872871447/10000000000000000:ℚ) true)

private def tree_adv330B0Span2p120_0 : ChartTree 21 6 :=
  .split 1 false
    (.split 2 true
      (.split 2 false
        (.split 1 true
          (.leaf leaf_adv330B0Span2p120_0_0)
          (.leaf leaf_adv330B0Span2p120_0_1))
        (.leaf leaf_adv330B0Span2p120_0_2))
      (.leaf leaf_adv330B0Span2p120_0_3))
    (.leaf leaf_adv330B0Span2p120_0_4)

private theorem support_adv330B0Span2p120_0 : ∀ j, ((model_adv330B0Span2p120_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p120_0_0_valid : leaf_adv330B0Span2p120_0_0.Valid model_adv330B0Span2p120_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false) leaf_adv330B0Span2p120_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p120_0_1_valid : leaf_adv330B0Span2p120_0_1.Valid model_adv330B0Span2p120_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p120_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p120_0_2_valid : leaf_adv330B0Span2p120_0_2.Valid model_adv330B0Span2p120_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p120_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p120_0_3_valid : leaf_adv330B0Span2p120_0_3.Valid model_adv330B0Span2p120_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) leaf_adv330B0Span2p120_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p120_0_4_valid : leaf_adv330B0Span2p120_0_4.Valid model_adv330B0Span2p120_0 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv330B0Span2p120_0_4 (by decide +kernel)

private theorem valid_adv330B0Span2p120_0 : tree_adv330B0Span2p120_0.Valid model_adv330B0Span2p120_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p120_0_0_valid,leaf_adv330B0Span2p120_0_1_valid⟩,leaf_adv330B0Span2p120_0_2_valid⟩,leaf_adv330B0Span2p120_0_3_valid⟩,leaf_adv330B0Span2p120_0_4_valid⟩

theorem middlePrimal_replay_adv330B0Span2p120_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p120_0.orders model_adv330B0Span2p120_0.signs := by
    simpa only [model_adv330B0Span2p120_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p120_0.orders model_adv330B0Span2p120_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p120_0.orders model_adv330B0Span2p120_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p120_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p120_0_0_valid
    · exact cap_adv330B0Span2p120_0_1_valid
    · exact cap_adv330B0Span2p120_0_2_valid
    · exact cap_adv330B0Span2p120_0_3_valid
    · exact cap_adv330B0Span2p120_0_4_valid
    · exact cap_adv330B0Span2p120_0_5_valid
  have hExtra : model_adv330B0Span2p120_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p120_0.extra.bound := by
    simp only [model_adv330B0Span2p120_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p120_0.signs i (model_adv330B0Span2p120_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p120_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p120_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p120_0 valid_adv330B0Span2p120_0
private def cap_adv330B0Span2p120_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p120_1_1_valid : cap_adv330B0Span2p120_1_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p120_1_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p120_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(154531/12500000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p120_1_2_valid : cap_adv330B0Span2p120_1_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p120_1_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p120_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(1245071/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p120_1_3_valid : cap_adv330B0Span2p120_1_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p120_1_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p120_1_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(2129951/20000000:ℚ),(5907029/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p120_1_4_valid : cap_adv330B0Span2p120_1_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p120_1_4) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p120_1_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p120_1_9_valid : cap_adv330B0Span2p120_1_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p120_1_9) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p120_1_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p120_1_11_valid : cap_adv330B0Span2p120_1_11.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p120_1_11) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p120_1 : ChartReplay 64 46 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 258050307817836814274399191838352674625230012385460897339475810723716286331148348121334970318684993702036282215102714840433562744173791440425409748024598301580673638775823644652979215094096536542692937049236574064209317813185687364598761222462935308302775042574382022608130334660839323103766564343454625811855508513109840719682190003014829516685448726712780358131079807383314791988671327936528428811099350367200713207783895033677975749504964038174793973529829059883390591104556317288734241862235975301644094752870144003937344036024150151987452789893653942073330572804090708812609391255496963906430819073930564570870856863028240370253533324210974716587399613989156661634581608534510079233112010950648344002872990521677319273957107241537807969812745278233583493711351480385917809010723128606950894458345608823088031406895191178876116768939414646343132722127777634021340503641928449393171130890771276506157604118863869597111197715437248776470121135568077949683007265115461917576105988757025852791322621056915591600933717044742152065965784648319612885899183634013422323409592495463422558272077889730418705185668088850268962406248364517713641011371745860093587220880984816505192166630196886781087 j.val
  caps := ![cap_adv330B0Span2p120_0_1,cap_adv330B0Span2p120_1_1,cap_adv330B0Span2p120_1_2,cap_adv330B0Span2p120_1_3,cap_adv330B0Span2p120_1_4,cap_adv330B0Span2p120_0_3,cap_adv330B0Span2p120_0_4,cap_adv330B0Span2p120_0_0,cap_adv330B0Span2p120_0_2,cap_adv330B0Span2p120_1_9,cap_adv330B0Span2p120_0_5,cap_adv330B0Span2p120_1_11]
  extra := asRow 0 0

private def leaf_adv330B0Span2p120_1_0 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3640350673002825052521301165101190700650473741962877319761397105518190152332920569180441631241981175003756676278140675988501783223844475092483792101536767706940846131382195306479086772714452481566827971793114247766682318065556115859294913738940546 (-1048209121266460809/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p120_1_1 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3530625161502571413588074768851681358244904082350629855370455809656654959934207807204954948986921540976158344238037100134253623936597266426063890491685267957830549404614190671270088538019152955984926109300871002292427338537090250795102389284081792 (-508307283575114283/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p120_1_2 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3578823992188044386506928367659173796948774614784446889292907728493374318013679363655819955879654793792398775626696860128953034561572366749420209400045131371160406906626519538239929658093724124816310726062606870929654714064776389543041003113369730 (-1030492991691000381/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p120_1_3 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3549235902347915457947907800561983155227629820392341315217404255481955502392532118264176260152960906252610075283290602306201306828217242430256113567197176904727757682305967698306615447433053435672399434112159231066831219942011415156658300593688704 (-2043946693568380683/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p120_1_4 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3611650939804288213094174358408078375550079371547244315698530458796827655286531040345032257504425421098639038950559648824783099993628997658217104200734519407957265337951612184385708980203424826621069532659753967305305881496622120973388937040687232 (-1039945271591358519/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p120_1_5 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3297643591152768265065552107893459012750709375428145954580535194561075226170762572647062667897074284671180666952361425340681450191486060533716671669341722478898320156036948480898079796114902442189103406336288897197451139535360806002437746916003968 (-37981176776425701/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p120_1_6 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3088241291949540472681448656209846132719843961620051346185865657901971968748428755638198292782033308490326935921685146007311756750409506723721134613945178649404361784578000886722997376616922127722453766161921092896831476508178081951902744457138306 (-71138702085007431/20000000000000000:ℚ) true)
private def leaf_adv330B0Span2p120_1_7 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3424400670142755328338825481118332303676252369634652183395597771065381347080999490432409584482897322876794943019772811034622623549225932134785915046065757713253439739344687423253394160967689356995937395372613439477826786483141924436882002546598016 (-19720561829601081/5000000000000000:ℚ) true)
private def leaf_adv330B0Span2p120_1_8 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3538472034002706993143950601275582529772965066499547789634384023663783872881511624672691679738160103163946262884513688428018064912679578071914996852005358708736370768160820415895430756187676234410630145582153728201639511326913491961958360454054018 (-127359250710108033/31250000000000000:ℚ) true)
private def leaf_adv330B0Span2p120_1_9 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3564133574984468327292376156807112620522912873251428483299738683284256532392570162311426410697583348974047351414863674314511955031252973593417602087616897442072746957622843965501448573699154469853037401195946473755804380856138149437658483760849024 (-2052526039950350052153/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p120_1_10 : ReplayLeaf 46 12 := (decodeReplayLeaf 16 3633364443209295278832841919440865671012770491775358291802519856352566438765335209088189718161497090803193478069077747213645539117898529108991692729708690228751284879005017259457518519105139500355919462936681092515585242556623904282369842980241538 (-1046197495288151427/250000000000000000:ℚ) true)

private def tree_adv330B0Span2p120_1 : ChartTree 46 12 :=
  .split 2 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 false
                  (.split 2 true
                    (.split 1 true
                      (.leaf leaf_adv330B0Span2p120_1_0)
                      (.leaf leaf_adv330B0Span2p120_1_1))
                    (.leaf leaf_adv330B0Span2p120_1_2))
                  (.leaf leaf_adv330B0Span2p120_1_3))
                (.leaf leaf_adv330B0Span2p120_1_4))
              (.leaf leaf_adv330B0Span2p120_1_5))
            (.leaf leaf_adv330B0Span2p120_1_6))
          (.leaf leaf_adv330B0Span2p120_1_7))
        (.leaf leaf_adv330B0Span2p120_1_8))
      (.leaf leaf_adv330B0Span2p120_1_9))
    (.leaf leaf_adv330B0Span2p120_1_10)

private theorem support_adv330B0Span2p120_1 : ∀ j, ((model_adv330B0Span2p120_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p120_1_0_valid : leaf_adv330B0Span2p120_1_0.Valid model_adv330B0Span2p120_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false) leaf_adv330B0Span2p120_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p120_1_1_valid : leaf_adv330B0Span2p120_1_1.Valid model_adv330B0Span2p120_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span2p120_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p120_1_2_valid : leaf_adv330B0Span2p120_1_2.Valid model_adv330B0Span2p120_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv330B0Span2p120_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p120_1_3_valid : leaf_adv330B0Span2p120_1_3.Valid model_adv330B0Span2p120_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv330B0Span2p120_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p120_1_4_valid : leaf_adv330B0Span2p120_1_4.Valid model_adv330B0Span2p120_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv330B0Span2p120_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p120_1_5_valid : leaf_adv330B0Span2p120_1_5.Valid model_adv330B0Span2p120_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p120_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p120_1_6_valid : leaf_adv330B0Span2p120_1_6.Valid model_adv330B0Span2p120_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span2p120_1_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p120_1_7_valid : leaf_adv330B0Span2p120_1_7.Valid model_adv330B0Span2p120_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p120_1_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p120_1_8_valid : leaf_adv330B0Span2p120_1_8.Valid model_adv330B0Span2p120_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B0Span2p120_1_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p120_1_9_valid : leaf_adv330B0Span2p120_1_9.Valid model_adv330B0Span2p120_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) leaf_adv330B0Span2p120_1_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p120_1_10_valid : leaf_adv330B0Span2p120_1_10.Valid model_adv330B0Span2p120_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B0Span2p120_1_10 (by decide +kernel)

private theorem valid_adv330B0Span2p120_1 : tree_adv330B0Span2p120_1.Valid model_adv330B0Span2p120_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p120_1_0_valid,leaf_adv330B0Span2p120_1_1_valid⟩,leaf_adv330B0Span2p120_1_2_valid⟩,leaf_adv330B0Span2p120_1_3_valid⟩,leaf_adv330B0Span2p120_1_4_valid⟩,leaf_adv330B0Span2p120_1_5_valid⟩,leaf_adv330B0Span2p120_1_6_valid⟩,leaf_adv330B0Span2p120_1_7_valid⟩,leaf_adv330B0Span2p120_1_8_valid⟩,leaf_adv330B0Span2p120_1_9_valid⟩,leaf_adv330B0Span2p120_1_10_valid⟩

theorem middlePrimal_replay_adv330B0Span2p120_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p120_1.orders model_adv330B0Span2p120_1.signs := by
    simpa only [model_adv330B0Span2p120_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p120_1.orders model_adv330B0Span2p120_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p120_1.orders model_adv330B0Span2p120_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p120_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p120_0_1_valid
    · exact cap_adv330B0Span2p120_1_1_valid
    · exact cap_adv330B0Span2p120_1_2_valid
    · exact cap_adv330B0Span2p120_1_3_valid
    · exact cap_adv330B0Span2p120_1_4_valid
    · exact cap_adv330B0Span2p120_0_3_valid
    · exact cap_adv330B0Span2p120_0_4_valid
    · exact cap_adv330B0Span2p120_0_0_valid
    · exact cap_adv330B0Span2p120_0_2_valid
    · exact cap_adv330B0Span2p120_1_9_valid
    · exact cap_adv330B0Span2p120_0_5_valid
    · exact cap_adv330B0Span2p120_1_11_valid
  have hExtra : model_adv330B0Span2p120_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p120_1.extra.bound := by
    simp only [model_adv330B0Span2p120_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p120_1.signs i (model_adv330B0Span2p120_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p120_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p120_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p120_1 valid_adv330B0Span2p120_1

private def model_adv330B0Span2p120_2 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 116599381154566560895840153015252969462235581672406416069948371737730859044867599904652499122168626160749702163888116652386510859499791820882689556279602570 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p120_2_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3633015857126657487630606689956737784162155393855066155764673905531450007328607592246167883860472191443773477060676950782739961951785819388829388828670432398609759409830611358682482503922943462930021938164722683343540812835000127335720234620289058 (-2092194208305829032921/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p120_2 : ChartTree 6 0 :=
  .leaf leaf_adv330B0Span2p120_2_0

private theorem support_adv330B0Span2p120_2 : ∀ j, ((model_adv330B0Span2p120_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p120_2_0_valid : leaf_adv330B0Span2p120_2_0.Valid model_adv330B0Span2p120_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p120_2_0 (by decide +kernel)

private theorem valid_adv330B0Span2p120_2 : tree_adv330B0Span2p120_2.Valid model_adv330B0Span2p120_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p120_2_0_valid

theorem middlePrimal_replay_adv330B0Span2p120_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p120_2.orders model_adv330B0Span2p120_2.signs := by
    simpa only [model_adv330B0Span2p120_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p120_2.orders model_adv330B0Span2p120_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p120_2.orders model_adv330B0Span2p120_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p120_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p120_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p120_2.extra.bound := by
    simp only [model_adv330B0Span2p120_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p120_2.signs i (model_adv330B0Span2p120_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p120_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p120_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p120_2 valid_adv330B0Span2p120_2
private def model_adv330B0Span2p120_3 : ChartReplay 64 13 3 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1826443667570636972769951150264977571367231416231124718010473863748494341360161735048104875612142014368991573784971756533521063300310304191536582112044844710243834339596564828712054351984188841560013176163863188504562841620167568984149556417157088328368117876981984320140002118222916690491389334197144815249589231852324876440262975272282 j.val
  caps := ![cap_adv330B0Span2p120_1_9,cap_adv330B0Span2p120_0_5,cap_adv330B0Span2p120_0_0]
  extra := asRow 0 0

private def leaf_adv330B0Span2p120_3_0 : ReplayLeaf 13 3 := (decodeReplayLeaf 16 3632315012344057802405013537808386489473262142799359004442941630704040768842413616447936319595401085965902579308636412575886103579970128958848462980305056460510315081513443683869516419859459212027149086989874994575541469285308742378452526993252480 (-2091790602573278901/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p120_3_1 : ReplayLeaf 13 3 := (decodeReplayLeaf 16 3511187013835059319432240763496869949616101943558251464435280693134529492683703059015667931930789222867951579977756498190567318653659487281240481064001462609303131471194642886978194237743656623191304908300361907198923486022981073767725422548512898 (-2022035011472469593397/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p120_3_2 : ReplayLeaf 13 3 := (decodeReplayLeaf 16 2711807288910251415248186395563932446678039122246417911756296628836990952262835747845474384043197993719281219057507668322527013729379035903123090094985899478275500632342607292612693770661193448156178962662981570590540149627884194680547059818074240 (-418071814120326206523/100000000000000000000:ℚ) true)

private def tree_adv330B0Span2p120_3 : ChartTree 13 3 :=
  .split 2 false
    (.leaf leaf_adv330B0Span2p120_3_0)
    (.split 1 false
      (.leaf leaf_adv330B0Span2p120_3_1)
      (.leaf leaf_adv330B0Span2p120_3_2))

private theorem support_adv330B0Span2p120_3 : ∀ j, ((model_adv330B0Span2p120_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p120_3_0_valid : leaf_adv330B0Span2p120_3_0.Valid model_adv330B0Span2p120_3 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_3) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv330B0Span2p120_3_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p120_3_1_valid : leaf_adv330B0Span2p120_3_1.Valid model_adv330B0Span2p120_3 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_3) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_adv330B0Span2p120_3_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p120_3_2_valid : leaf_adv330B0Span2p120_3_2.Valid model_adv330B0Span2p120_3 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p120_3) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true) leaf_adv330B0Span2p120_3_2 (by decide +kernel)

private theorem valid_adv330B0Span2p120_3 : tree_adv330B0Span2p120_3.Valid model_adv330B0Span2p120_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv330B0Span2p120_3_0_valid,⟨leaf_adv330B0Span2p120_3_1_valid,leaf_adv330B0Span2p120_3_2_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p120_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p120_3.orders model_adv330B0Span2p120_3.signs := by
    simpa only [model_adv330B0Span2p120_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p120_3.orders model_adv330B0Span2p120_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p120_3.orders model_adv330B0Span2p120_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p120_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p120_1_9_valid
    · exact cap_adv330B0Span2p120_0_5_valid
    · exact cap_adv330B0Span2p120_0_0_valid
  have hExtra : model_adv330B0Span2p120_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p120_3.extra.bound := by
    simp only [model_adv330B0Span2p120_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p120_3.signs i (model_adv330B0Span2p120_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p120_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p120_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p120_3 valid_adv330B0Span2p120_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p120_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p120_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p120_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p120_3 p ha hb X h

#print axioms solution
