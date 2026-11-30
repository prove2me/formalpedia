-- Prove2me | solution 1 for Hlawka330.advB0Span2p45
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:14:44.346825+00:00
-- url     : https://prove2.me/submissions/fa33f6ec-bcf0-412d-a4b8-749f01b07f32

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
private def cap_adv330B0Span2p45_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p45_0_0_valid : cap_adv330B0Span2p45_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p45_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p45_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p45_0_1_valid : cap_adv330B0Span2p45_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p45_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p45_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p45_0_2_valid : cap_adv330B0Span2p45_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p45_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p45_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p45_0_3_valid : cap_adv330B0Span2p45_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p45_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p45_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p45_0_4_valid : cap_adv330B0Span2p45_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p45_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p45_0 : ChartReplay 64 12 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 17122385821900533167044802019418481253015624738030109938501302950969344528932279000501816681383905210456776029391445266967647434685440141088022490613312913765889166667712784716399568354095213991592703178927607333893225186111857290477355625553252150797243649122665926053029052605080802721105614972464440231560449 j.val
  caps := ![cap_adv330B0Span2p45_0_0,cap_adv330B0Span2p45_0_1,cap_adv330B0Span2p45_0_2,cap_adv330B0Span2p45_0_3,cap_adv330B0Span2p45_0_4]
  extra := asRow 0 0

private def leaf_adv330B0Span2p45_0_0 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 2956421991846154211165258758970181664656588077420857799286743035666241689190735337726335865529359664119588728223813435020255045888788007143028056513355125750448459589858987276284843736481316750905890146839099124639420018129250503284145268852842752 (-418941092347451121837/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p45_0_1 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 1404789958206692265213552665444979021539645233831822862961145145346075872173449752474600946264686729826729899535302830239390147122058501676412748719819401503691274184363052717515910644008701771600154017353133691924687383956686375266336914560266496 (-82871919787849039101/20000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p45_0_2 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 3442645034851329782337311592123662107832476362414080086128172316261312259319087620256160875762372328431285227282712491301416843520310702170096121322966515201977044594015444134968314327644227189119981156024655299107135028759345331513267420528869506 (-61955086592211352203/15625000000000000000:ℚ) true)
private def leaf_adv330B0Span2p45_0_3 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 3423398175847861489834179104408899542316157044602803211141599152497248490666834038802071014900372477544191281132757861411470136817308909591385604734393109041630489152639317083291742431581100286486001330350133422075624570333216583389140733832769666 (-1020407016672536346843/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p45_0 : ChartTree 12 5 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv330B0Span2p45_0_0)
        (.leaf leaf_adv330B0Span2p45_0_1))
      (.leaf leaf_adv330B0Span2p45_0_2))
    (.leaf leaf_adv330B0Span2p45_0_3)

private theorem support_adv330B0Span2p45_0 : ∀ j, ((model_adv330B0Span2p45_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p45_0_0_valid : leaf_adv330B0Span2p45_0_0.Valid model_adv330B0Span2p45_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p45_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv330B0Span2p45_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p45_0_1_valid : leaf_adv330B0Span2p45_0_1.Valid model_adv330B0Span2p45_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p45_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p45_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p45_0_2_valid : leaf_adv330B0Span2p45_0_2.Valid model_adv330B0Span2p45_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p45_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span2p45_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p45_0_3_valid : leaf_adv330B0Span2p45_0_3.Valid model_adv330B0Span2p45_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p45_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p45_0_3 (by decide +kernel)

private theorem valid_adv330B0Span2p45_0 : tree_adv330B0Span2p45_0.Valid model_adv330B0Span2p45_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv330B0Span2p45_0_0_valid,leaf_adv330B0Span2p45_0_1_valid⟩,leaf_adv330B0Span2p45_0_2_valid⟩,leaf_adv330B0Span2p45_0_3_valid⟩

theorem middlePrimal_replay_adv330B0Span2p45_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p45_0.orders model_adv330B0Span2p45_0.signs := by
    simpa only [model_adv330B0Span2p45_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p45_0.orders model_adv330B0Span2p45_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p45_0.orders model_adv330B0Span2p45_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p45_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p45_0_0_valid
    · exact cap_adv330B0Span2p45_0_1_valid
    · exact cap_adv330B0Span2p45_0_2_valid
    · exact cap_adv330B0Span2p45_0_3_valid
    · exact cap_adv330B0Span2p45_0_4_valid
  have hExtra : model_adv330B0Span2p45_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p45_0.extra.bound := by
    simp only [model_adv330B0Span2p45_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p45_0.signs i (model_adv330B0Span2p45_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p45_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p45_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p45_0 valid_adv330B0Span2p45_0
private def model_adv330B0Span2p45_1 : ChartReplay 64 13 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2038922716316528792975474478564745951214850199092995595979607442815302099421651340769125258697403041741254299373450375125298549822428812432129001926955047804660046713273463284119654453063243275177230585255443374921786019835529173956379848726533802869041549671753910980604359295405445143608248846081251076015842823151344026786109844711113 j.val
  caps := ![cap_adv330B0Span2p45_0_1,cap_adv330B0Span2p45_0_2,cap_adv330B0Span2p45_0_4,cap_adv330B0Span2p45_0_3]
  extra := asRow 0 0

private def leaf_adv330B0Span2p45_1_0 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 3064775142625942549605301250358539909867379406065939078323409534590556157875252708532218999923046211903725103609032371295514137619152657419068662908250217527154066101739291102967519981144199319410161464316574133791586435765544381159768016385257606 (-1048228606189940739291/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p45_1_1 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 982545367620017758294095645136865665364235149475964016313560660971278305595992507267666518459865002278468136800667713280104185022388518594703879930693090814315096537716171714821104046941564427214093610851029860295914002019226621865120284717146246 (-510420717232263/125000000000000:ℚ) true)
private def leaf_adv330B0Span2p45_1_2 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 3250102315249943136992361467018641503146889940400324206607781504306067605873214358562204961999855531535939613773741202817289391188537401621460617748049019416861386302804873095916889580708617764758019736753283701268570267548060593944285834934333570 (-508941447238100463147/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p45_1 : ChartTree 13 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv330B0Span2p45_1_0)
      (.leaf leaf_adv330B0Span2p45_1_1))
    (.leaf leaf_adv330B0Span2p45_1_2)

private theorem support_adv330B0Span2p45_1 : ∀ j, ((model_adv330B0Span2p45_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p45_1_0_valid : leaf_adv330B0Span2p45_1_0.Valid model_adv330B0Span2p45_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p45_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p45_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p45_1_1_valid : leaf_adv330B0Span2p45_1_1.Valid model_adv330B0Span2p45_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p45_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p45_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p45_1_2_valid : leaf_adv330B0Span2p45_1_2.Valid model_adv330B0Span2p45_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p45_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p45_1_2 (by decide +kernel)

private theorem valid_adv330B0Span2p45_1 : tree_adv330B0Span2p45_1.Valid model_adv330B0Span2p45_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p45_1_0_valid,leaf_adv330B0Span2p45_1_1_valid⟩,leaf_adv330B0Span2p45_1_2_valid⟩

theorem middlePrimal_replay_adv330B0Span2p45_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p45_1.orders model_adv330B0Span2p45_1.signs := by
    simpa only [model_adv330B0Span2p45_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p45_1.orders model_adv330B0Span2p45_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p45_1.orders model_adv330B0Span2p45_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p45_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p45_0_1_valid
    · exact cap_adv330B0Span2p45_0_2_valid
    · exact cap_adv330B0Span2p45_0_4_valid
    · exact cap_adv330B0Span2p45_0_3_valid
  have hExtra : model_adv330B0Span2p45_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p45_1.extra.bound := by
    simp only [model_adv330B0Span2p45_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p45_1.signs i (model_adv330B0Span2p45_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p45_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p45_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p45_1 valid_adv330B0Span2p45_1
private def model_adv330B0Span2p45_2 : ChartReplay 64 21 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1607688830894987089022848802473321358830459436215837422667677134273773712525978722855612474630661601253940623607595768808414296369005761647716347144677557957903798088508329748767989926448617451656395358048246297102198901082727177956355339719039452976277705629151830478367162254567982014654720297491679025895922215736969982413826024446390627675442207141374933436284878642702232481030305340033509188699494313962219054944440464892899329964312847083557915760144687202266404340640273025179852514473501527596000208500719576451742899784328370998137903 j.val
  caps := ![cap_adv330B0Span2p45_0_1,cap_adv330B0Span2p45_0_2,cap_adv330B0Span2p45_0_3,cap_adv330B0Span2p45_0_4]
  extra := asRow 0 0

private def leaf_adv330B0Span2p45_2_0 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 374315997532831316406269629642267359173416370429322031792976539782530903523793921795623689488867256035876575006258311680399821032302009111415918057267082791369197272534476105899569035834286950921857969546108741178854969653344603768493759164219648 (-2049200735344451174013/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p45_2_1 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 1444801535092775558605060761227250081922129180234027211021071719647997083421100638729930811598869150536771308193638765244854160457630202048280328164014903852994046959972559113572992851610974784618041157580032084228977887421150802010898713729884289 (-2077480267315502567829/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p45_2_2 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 1901561930279340323901476768993713649019165621514784035374861261415001210253960582951505139195347424336203349499725569605283006639601380256093614425638722659182174067489027576997357081402032662341311564164849478766596284722652147123723334364123394 (-1023281628448052369907/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p45_2_3 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 2080781826809176623913276293963271747936852356769998512498455070766891036409500827925425628333784664111580601971363579336721249669271141539419514301984905704941999227440760803806227559836579839499854428399861001171522914611536530050839550416543874 (-2060332756412413967343/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p45_2_4 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 1936259047568555778658788309375594577958203497382008966568330322543146332549570639778494843454984851612316387076354660972443384710566839136296263281140114972576867428301269580972506007542115840319075439415478224760328857854448509189695571132215426 (-20337603477765012729/5000000000000000000:ℚ) true)

private def tree_adv330B0Span2p45_2 : ChartTree 21 4 :=
  .split 1 true
    (.split 1 false
      (.split 0 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p45_2_0)
          (.leaf leaf_adv330B0Span2p45_2_1))
        (.leaf leaf_adv330B0Span2p45_2_2))
      (.leaf leaf_adv330B0Span2p45_2_3))
    (.leaf leaf_adv330B0Span2p45_2_4)

private theorem support_adv330B0Span2p45_2 : ∀ j, ((model_adv330B0Span2p45_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p45_2_0_valid : leaf_adv330B0Span2p45_2_0.Valid model_adv330B0Span2p45_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p45_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p45_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p45_2_1_valid : leaf_adv330B0Span2p45_2_1.Valid model_adv330B0Span2p45_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p45_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p45_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p45_2_2_valid : leaf_adv330B0Span2p45_2_2.Valid model_adv330B0Span2p45_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p45_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p45_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p45_2_3_valid : leaf_adv330B0Span2p45_2_3.Valid model_adv330B0Span2p45_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p45_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p45_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p45_2_4_valid : leaf_adv330B0Span2p45_2_4.Valid model_adv330B0Span2p45_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p45_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p45_2_4 (by decide +kernel)

private theorem valid_adv330B0Span2p45_2 : tree_adv330B0Span2p45_2.Valid model_adv330B0Span2p45_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p45_2_0_valid,leaf_adv330B0Span2p45_2_1_valid⟩,leaf_adv330B0Span2p45_2_2_valid⟩,leaf_adv330B0Span2p45_2_3_valid⟩,leaf_adv330B0Span2p45_2_4_valid⟩

theorem middlePrimal_replay_adv330B0Span2p45_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p45_2.orders model_adv330B0Span2p45_2.signs := by
    simpa only [model_adv330B0Span2p45_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p45_2.orders model_adv330B0Span2p45_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p45_2.orders model_adv330B0Span2p45_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p45_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p45_0_1_valid
    · exact cap_adv330B0Span2p45_0_2_valid
    · exact cap_adv330B0Span2p45_0_3_valid
    · exact cap_adv330B0Span2p45_0_4_valid
  have hExtra : model_adv330B0Span2p45_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p45_2.extra.bound := by
    simp only [model_adv330B0Span2p45_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p45_2.signs i (model_adv330B0Span2p45_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p45_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p45_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p45_2 valid_adv330B0Span2p45_2
private def model_adv330B0Span2p45_3 : ChartReplay 64 12 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 26342382164188650085356637335105535063822888585835013225239063107956596511546205304575287743094941026059940439261898002846810255170938203672339167452541148553245216042317134311638892469361586161563216834135435080034435100887986283822253537972556166724886456816524083007646058861325868473006816774737059475118213 j.val
  caps := ![cap_adv330B0Span2p45_0_0,cap_adv330B0Span2p45_0_1,cap_adv330B0Span2p45_0_2,cap_adv330B0Span2p45_0_4,cap_adv330B0Span2p45_0_3]
  extra := asRow 0 0

private def leaf_adv330B0Span2p45_3_0 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 672024296545775473452072678196838852685450465051869027286545021226996429488887489259345620301627198818498561245124686228319462861375894104577577690062601450685183498670889401555500131634613739882784501805747379491669193014506557292960447087350016 (-52413713756393163/12500000000000000:ℚ) true)
private def leaf_adv330B0Span2p45_3_1 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 919793725669440646095845741942151672611324945640833106782352571725141984279165120250213562930003103514671770485025565420464643313407178414660779567306808926983925441643209559360379379899976342829106847230926332586165498229826422933436944079458560 (-516362584089170967909/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p45_3_2 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 3445523533331823715577434269286398383327941992650087876553254786872466348699881900868830919575835623770212984607557765676400655780962234917437864603342868428795241605625945369586584152383351318297361924578694818555016844852351347675824886499848322 (-248027558934049249599/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p45_3_3 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 3149916049569207471639240098666719483382692307370345891801482944254394675234873865168164779817430338887181626057630907251315711490486189255655995658826998805915985118725254220730492770388029432024414530464747467224949047611918661874200225657147522 (-1007322615027691031001/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p45_3 : ChartTree 12 5 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv330B0Span2p45_3_0)
        (.leaf leaf_adv330B0Span2p45_3_1))
      (.leaf leaf_adv330B0Span2p45_3_2))
    (.leaf leaf_adv330B0Span2p45_3_3)

private theorem support_adv330B0Span2p45_3 : ∀ j, ((model_adv330B0Span2p45_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p45_3_0_valid : leaf_adv330B0Span2p45_3_0.Valid model_adv330B0Span2p45_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p45_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv330B0Span2p45_3_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p45_3_1_valid : leaf_adv330B0Span2p45_3_1.Valid model_adv330B0Span2p45_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p45_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p45_3_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p45_3_2_valid : leaf_adv330B0Span2p45_3_2.Valid model_adv330B0Span2p45_3 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p45_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span2p45_3_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p45_3_3_valid : leaf_adv330B0Span2p45_3_3.Valid model_adv330B0Span2p45_3 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p45_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p45_3_3 (by decide +kernel)

private theorem valid_adv330B0Span2p45_3 : tree_adv330B0Span2p45_3.Valid model_adv330B0Span2p45_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv330B0Span2p45_3_0_valid,leaf_adv330B0Span2p45_3_1_valid⟩,leaf_adv330B0Span2p45_3_2_valid⟩,leaf_adv330B0Span2p45_3_3_valid⟩

theorem middlePrimal_replay_adv330B0Span2p45_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p45_3.orders model_adv330B0Span2p45_3.signs := by
    simpa only [model_adv330B0Span2p45_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p45_3.orders model_adv330B0Span2p45_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p45_3.orders model_adv330B0Span2p45_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p45_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p45_0_0_valid
    · exact cap_adv330B0Span2p45_0_1_valid
    · exact cap_adv330B0Span2p45_0_2_valid
    · exact cap_adv330B0Span2p45_0_4_valid
    · exact cap_adv330B0Span2p45_0_3_valid
  have hExtra : model_adv330B0Span2p45_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p45_3.extra.bound := by
    simp only [model_adv330B0Span2p45_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p45_3.signs i (model_adv330B0Span2p45_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p45_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p45_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p45_3 valid_adv330B0Span2p45_3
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
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p45_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p45_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p45_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p45_3 p ha hb X h

#print axioms solution
