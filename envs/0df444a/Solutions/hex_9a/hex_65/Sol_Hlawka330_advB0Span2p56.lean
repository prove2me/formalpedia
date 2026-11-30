-- Prove2me | solution 1 for Hlawka330.advB0Span2p56
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:13:50.825171+00:00
-- url     : https://prove2.me/submissions/1c491a82-d5f8-4a4f-b168-924fb58a7251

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

private def model_adv330B0Span2p56_0 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p56_0_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 470093553999186146952851615907039266983672149324901507510110111691474118102563831596651989576515799347509385767752255992312352042519832463425088647147865653190671680668904557993878494857764810410831315538218770295249107758449418240 (-1027026856150247764677/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p56_0 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p56_0_0

private theorem support_adv330B0Span2p56_0 : ∀ j, ((model_adv330B0Span2p56_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p56_0_0_valid : leaf_adv330B0Span2p56_0_0.Valid model_adv330B0Span2p56_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_0) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p56_0_0 (by decide +kernel)

private theorem valid_adv330B0Span2p56_0 : tree_adv330B0Span2p56_0.Valid model_adv330B0Span2p56_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p56_0_0_valid

theorem middlePrimal_replay_adv330B0Span2p56_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p56_0.orders model_adv330B0Span2p56_0.signs := by
    simpa only [model_adv330B0Span2p56_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p56_0.orders model_adv330B0Span2p56_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p56_0.orders model_adv330B0Span2p56_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p56_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p56_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p56_0.extra.bound := by
    simp only [model_adv330B0Span2p56_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p56_0.signs i (model_adv330B0Span2p56_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p56_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p56_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p56_0 valid_adv330B0Span2p56_0
private def cap_adv330B0Span2p56_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p56_1_0_valid : cap_adv330B0Span2p56_1_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p56_1_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p56_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p56_1_1_valid : cap_adv330B0Span2p56_1_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p56_1_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p56_1_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p56_1_2_valid : cap_adv330B0Span2p56_1_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p56_1_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p56_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p56_1_3_valid : cap_adv330B0Span2p56_1_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p56_1_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p56_1_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p56_1_4_valid : cap_adv330B0Span2p56_1_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p56_1_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p56_1_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p56_1_5_valid : cap_adv330B0Span2p56_1_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p56_1_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p56_1_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4128705228821/5000000000000:ℚ),(10199801/25000000:ℚ),(72769/6250000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p56_1_6_valid : cap_adv330B0Span2p56_1_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p56_1_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p56_1_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1609332908053/2000000000000:ℚ),(40601759/100000000:ℚ),(9989031/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p56_1_7_valid : cap_adv330B0Span2p56_1_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p56_1_7) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p56_1_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p56_1_8_valid : cap_adv330B0Span2p56_1_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p56_1_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p56_1 : ChartReplay 64 68 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 110275973580953798906728868558840715616202038389233455974442799311141371133630802157442498802468782695453981171416983759710242841659614489636638137533843533643246236224214448924289413214635782997248726999336563849199239565300628555008767187562568333011865704236569555974600278723623666935055493783860801778174567197052747528290394308103248062472474494862323492121422875623453907079955917859802404370028013465049271546206373666853360175954912372845315509230358558126363004759577419277104398557503744121534382433610971714249655750429663580705959755947019214292313831468005314813114677934021599569034425556860951498676806479115431455931931282982531158846620291508538700482114656707037580702089572757482897105892502600343791067644947405786178775183981951730019496582097632473056359850197484955893992004592358449139914290464278779922226461145093039438513157531484009308930460650789204151968126373441829986490543828979066110596657768697175378840422279825825348319600177677487666440005800098242304310042246274579796204241245484377141618548114711839589800793768427015923533625813777660154466095973473624041235765706964384184101894930137878415681846745017160047583936698962319604669180823903645095877889758413083425755728848707772003584589115365672749021435360825801049684358981154906059081358069335623735446936211747790275273588299027427375810806451148305405405835443731125347981564966476020338226929670631455812062105725171688917275464850831100940189048701761293104683128106594854235565587233276767261428209951585632352868785805119336747974018864876247339588135559556922854188719002804293772635442593194610739366234602818851902578830310591503812552787083822213984470711993983149730310597404249778536974139300903218006438869755697318661185227641083754081255722293925017 j.val
  caps := ![cap_adv330B0Span2p56_1_0,cap_adv330B0Span2p56_1_1,cap_adv330B0Span2p56_1_2,cap_adv330B0Span2p56_1_3,cap_adv330B0Span2p56_1_4,cap_adv330B0Span2p56_1_5,cap_adv330B0Span2p56_1_6,cap_adv330B0Span2p56_1_7,cap_adv330B0Span2p56_1_8]
  extra := asRow 0 0

private def leaf_adv330B0Span2p56_1_0 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 2297669675480459241569042680307846823617322747421579127527121350317956757087203107307836387369555313187265395937362999436116057980643963972440043233404850808330679309520541584463371848338712610055997172280825906305250713228605539830803155064320129 (-1035590697271331283519/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_1 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 1869811971181731993843445750225648610426060526400011302102448833514466832430950249829430236067596293438050683772774652203464533730598999070054264246815836434930519598033166353482901978699693588352999896645315115390655877238519785462989086738882689 (-2056741762864532744667/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_2 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 1913996943694857109033316937135624791382227751275155802196177795674115904980818321257262811444158723403151188980246767621317570977352188986867742826867955042684950498719300924829713637673302691381306993236969778786192080103366246289605466217464068 (-2078864448418560400329/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_3 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 1765229660704532508484368085907338201967365193639935063140441553302344701645905591874269285269801986785375395704165612065337026575309847817379057487809638919527812115413071586671965485440133344036083867306816449856248669884836560143017595025977477 (-1031695808724671034699/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_4 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 1667370375779283584115099652700744948363367594543321424229396275032824633589517983987318104254955833320686820770325579287161948064822728987724432387645483707954740738076550840953451224090263538297474686811142433270072468670315353042075067489976449 (-2072756643472643462391/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_5 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 2191746703398279823180957224743243876587063488822993420634067647724100692613867031815303953813529163790789441697669407666873695694437286248556525361270309379027144957237086043813406504382100989098762134584388179538060406869821948321400326454354049 (-409852625532041861271/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_6 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 1192385255270403193257781554700419292963146700638738259097839906705792632254730103893908633329195242280638521471415177601110984855067757827227473216321755794312759343957888892988265889129263905907465730449156828369103024142940655368030877630402818 (-2072512280626089452811/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_7 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 1616546952100392775967076195949936474940108196687289935411864149469087288422366043055128615484155701048985348996893606888096093481889568729798451370610602797821506094362591151785397787631555258009574400682475414356866313284375094007788515013177604 (-65372799164958480699/15625000000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_8 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 1534696944702135731576414914820493329313229167593698031217185978813632231687954823327250157057491307456621196860531495780025391958356233583527488517314007053663000338891772494911870085530645744631102426041975513175257301777759583318323833138094341 (-524052341063224783287/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_9 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 1228038242847344722850192371043040330483479923669134235363367779885983818323574981009419955467823822294564332363732344933289253162397610756321953795548311719849429898704063453712064164097673751926672944509354643568139550592366319247375162001920129 (-2074036584770876457981/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_10 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 1040631587409815202592883551979320419443286291116537004982192666266277906162046687368835101207158526517027837067392708299669454438258362417939418575089009951900372059648010961648624181304160235393678393520274908155157563615405156974152148368339074 (-418756894472687516211/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_11 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 1338143206043920404152878189988681148596858734471698292374169183167766702011254367808710625279686322154044539932724843626408875280185706363167199071429709996467022301103329884245943734410776811502788693153092314160142893857436040833923869423448324 (-32723468174213769477/7812500000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_12 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 1037138667865035382717438363423324544659642713785485684735975242275614373600660892235104943123552451573913286128925929719586468938026310577472154247195498575610587835546409687083354964916091046864159976014830962074812796310278255900667303739543812 (-2084914296920202825441/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_13 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 962017468437495245472151237595431961829240618860856870346180071940265074247313050700347163003850517791466073331785619765473034853459058185987766604364051986592496206515825820535144349931971512556145209342421078601842049799015156865298482847252740 (-1042366258565924608749/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_14 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 2993061637183711248238371410223744640234753442597713393189317247478234565349868373783715059765592460657060100988352288095566550836164157114075906291500500320216132273713442717596429138882485030763256140521589987753820701233791351828733150009479302 (-62978554385109184851/15625000000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_15 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3156642669597688363665776725428218155315357328165435863688526655991850331405766699999660858084350884622563475590277326801626778596450658277944887994605776997288014753407133579179141986135530457633616556093601596538402607718468549259814152519319686 (-2038730718615968394561/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_16 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3194792099265665704683465293058427791850320393884763750863711723464635013713959133048826717751733490268146893054588924276992544401967131917397691100487760103000723434170990885420343163900009264423841579555826085756749193506399589148632673182175366 (-519041163272033791209/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p56_1_17 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3260446489389849609227595754143304299062510068505403556899380773692452023276173165098904705142564135507697574931924271911744628429091005011240520528566049887976148923925174993309599690679262231858721733014602984635725910923282053711862310422626438 (-1877637631572496917/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p56_1 : ChartTree 68 9 :=
  .split 2 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv330B0Span2p56_1_0)
        (.split 2 false
          (.split 0 true
            (.leaf leaf_adv330B0Span2p56_1_1)
            (.leaf leaf_adv330B0Span2p56_1_2))
          (.leaf leaf_adv330B0Span2p56_1_3)))
      (.split 2 false
        (.split 0 false
          (.split 1 true
            (.leaf leaf_adv330B0Span2p56_1_4)
            (.leaf leaf_adv330B0Span2p56_1_5))
          (.split 1 true
            (.split 0 true
              (.leaf leaf_adv330B0Span2p56_1_6)
              (.leaf leaf_adv330B0Span2p56_1_7))
            (.leaf leaf_adv330B0Span2p56_1_8)))
        (.split 1 true
          (.split 0 false
            (.leaf leaf_adv330B0Span2p56_1_9)
            (.split 0 true
              (.leaf leaf_adv330B0Span2p56_1_10)
              (.split 2 true
                (.split 1 true
                  (.leaf leaf_adv330B0Span2p56_1_11)
                  (.leaf leaf_adv330B0Span2p56_1_12))
                (.leaf leaf_adv330B0Span2p56_1_13))))
          (.leaf leaf_adv330B0Span2p56_1_14))))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv330B0Span2p56_1_15)
        (.leaf leaf_adv330B0Span2p56_1_16))
      (.leaf leaf_adv330B0Span2p56_1_17))

private theorem support_adv330B0Span2p56_1 : ∀ j, ((model_adv330B0Span2p56_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p56_1_0_valid : leaf_adv330B0Span2p56_1_0.Valid model_adv330B0Span2p56_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p56_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_1_valid : leaf_adv330B0Span2p56_1_1.Valid model_adv330B0Span2p56_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true false) leaf_adv330B0Span2p56_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_2_valid : leaf_adv330B0Span2p56_1_2.Valid model_adv330B0Span2p56_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true true) leaf_adv330B0Span2p56_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_3_valid : leaf_adv330B0Span2p56_1_3.Valid model_adv330B0Span2p56_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) leaf_adv330B0Span2p56_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_4_valid : leaf_adv330B0Span2p56_1_4.Valid model_adv330B0Span2p56_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true false) leaf_adv330B0Span2p56_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_5_valid : leaf_adv330B0Span2p56_1_5.Valid model_adv330B0Span2p56_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p56_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_6_valid : leaf_adv330B0Span2p56_1_6.Valid model_adv330B0Span2p56_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 0 true false) leaf_adv330B0Span2p56_1_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_7_valid : leaf_adv330B0Span2p56_1_7.Valid model_adv330B0Span2p56_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span2p56_1_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_8_valid : leaf_adv330B0Span2p56_1_8.Valid model_adv330B0Span2p56_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_adv330B0Span2p56_1_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_9_valid : leaf_adv330B0Span2p56_1_9.Valid model_adv330B0Span2p56_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p56_1_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_10_valid : leaf_adv330B0Span2p56_1_10.Valid model_adv330B0Span2p56_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 0 true false) leaf_adv330B0Span2p56_1_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_11_valid : leaf_adv330B0Span2p56_1_11.Valid model_adv330B0Span2p56_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false) leaf_adv330B0Span2p56_1_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_12_valid : leaf_adv330B0Span2p56_1_12.Valid model_adv330B0Span2p56_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span2p56_1_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_13_valid : leaf_adv330B0Span2p56_1_13.Valid model_adv330B0Span2p56_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv330B0Span2p56_1_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_14_valid : leaf_adv330B0Span2p56_1_14.Valid model_adv330B0Span2p56_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true true) leaf_adv330B0Span2p56_1_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_15_valid : leaf_adv330B0Span2p56_1_15.Valid model_adv330B0Span2p56_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p56_1_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_16_valid : leaf_adv330B0Span2p56_1_16.Valid model_adv330B0Span2p56_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p56_1_16 (by decide +kernel)
private theorem leaf_adv330B0Span2p56_1_17_valid : leaf_adv330B0Span2p56_1_17.Valid model_adv330B0Span2p56_1 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p56_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true true) leaf_adv330B0Span2p56_1_17 (by decide +kernel)

private theorem valid_adv330B0Span2p56_1 : tree_adv330B0Span2p56_1.Valid model_adv330B0Span2p56_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv330B0Span2p56_1_0_valid,⟨⟨leaf_adv330B0Span2p56_1_1_valid,leaf_adv330B0Span2p56_1_2_valid⟩,leaf_adv330B0Span2p56_1_3_valid⟩⟩,⟨⟨⟨leaf_adv330B0Span2p56_1_4_valid,leaf_adv330B0Span2p56_1_5_valid⟩,⟨⟨leaf_adv330B0Span2p56_1_6_valid,leaf_adv330B0Span2p56_1_7_valid⟩,leaf_adv330B0Span2p56_1_8_valid⟩⟩,⟨⟨leaf_adv330B0Span2p56_1_9_valid,⟨leaf_adv330B0Span2p56_1_10_valid,⟨⟨leaf_adv330B0Span2p56_1_11_valid,leaf_adv330B0Span2p56_1_12_valid⟩,leaf_adv330B0Span2p56_1_13_valid⟩⟩⟩,leaf_adv330B0Span2p56_1_14_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p56_1_15_valid,leaf_adv330B0Span2p56_1_16_valid⟩,leaf_adv330B0Span2p56_1_17_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p56_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p56_1.orders model_adv330B0Span2p56_1.signs := by
    simpa only [model_adv330B0Span2p56_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p56_1.orders model_adv330B0Span2p56_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p56_1.orders model_adv330B0Span2p56_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p56_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p56_1_0_valid
    · exact cap_adv330B0Span2p56_1_1_valid
    · exact cap_adv330B0Span2p56_1_2_valid
    · exact cap_adv330B0Span2p56_1_3_valid
    · exact cap_adv330B0Span2p56_1_4_valid
    · exact cap_adv330B0Span2p56_1_5_valid
    · exact cap_adv330B0Span2p56_1_6_valid
    · exact cap_adv330B0Span2p56_1_7_valid
    · exact cap_adv330B0Span2p56_1_8_valid
  have hExtra : model_adv330B0Span2p56_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p56_1.extra.bound := by
    simp only [model_adv330B0Span2p56_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p56_1.signs i (model_adv330B0Span2p56_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p56_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p56_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p56_1 valid_adv330B0Span2p56_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![false,true,true]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p56_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p56_1 p ha hb X h

#print axioms solution
