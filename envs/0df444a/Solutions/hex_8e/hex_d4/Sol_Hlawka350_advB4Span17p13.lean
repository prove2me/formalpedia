-- Prove2me | solution 1 for Hlawka350.advB4Span17p13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:29:20.503209+00:00
-- url     : https://prove2.me/submissions/b8b65ab4-3cd1-43a9-9d16-95c7d9c5284e

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB4Span17N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10213671495644, 10213671495647), (10428541745022, 10428541745025), (10644599157107, 10644599157110),
  (10861832424766, 10861832424769), (11080230513726, 11080230513729), (11299782652114, 11299782652117), (11520478320552, 11520478320555),
  (11742307242755, 11742307242758), (11965259376601, 11965259376604), (12189324905660, 12189324905663), (12414494231127, 12414494231130),
  (12640757964154, 12640757964157), (12868106918549, 12868106918552), (13096532103819, 13096532103822), (13326024718541, 13326024718544),
  (13556576144034, 13556576144037), (13788177938327, 13788177938330), (14020821830387, 14020821830390), (14254499714620, 14254499714623),
  (14489203645595, 14489203645598), (14724925833011, 14724925833014), (14961658636872, 14961658636875), (15199394562870, 15199394562873),
  (15438126257964, 15438126257967), (15677846506131, 15677846506134), (15918548224307, 15918548224310), (16160224458477, 16160224458480),
  (16402868379934, 16402868379937), (16646473281675, 16646473281678), (16891032574952, 16891032574955), (17136539785939, 17136539785942),
  (17382988552544, 17382988552547), (17630372621331, 17630372621334), (17878685844562, 17878685844565), (18127922177347, 18127922177350),
  (18378075674903, 18378075674906), (18629140489904, 18629140489907), (18881110869939, 18881110869942), (19133981155050, 19133981155053),
  (19387745775362, 19387745775365), (19642399248796, 19642399248799), (19897936178861, 19897936178864), (20154351252519, 20154351252522),
  (20411639238128, 20411639238131), (20669794983452, 20669794983455), (20928813413733, 20928813413736), (21188689529835, 21188689529838),
  (21449418406444, 21449418406447), (21710995190325, 21710995190328), (21973415098640, 21973415098643), (22236673417317, 22236673417320),
  (22500765499472, 22500765499475), (22765686763875, 22765686763878), (23031432693473, 23031432693476), (23297998833953, 23297998833956),
  (23565380792347, 23565380792350), (23833574235686, 23833574235689), (24102574889689, 24102574889692), (24372378537491, 24372378537494),
  (24642981018414, 24642981018417), (24914378226768, 24914378226771), (25186566110689, 25186566110692), (25459540671016, 25459540671019),
  (25733297960187, 25733297960190)
]

def supportGridAdverse375BLowerB4Span17N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB4Span17N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB4Span17N64 : supportGridAdverse375BLowerB4Span17N64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (37/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2060337413637/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (279353823597/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12060337413637/10000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12060337413637/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(37/10:ℚ)) ⟨12060337413637, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6728553265811/5000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6728553265811/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(37/10:ℚ)) ⟨6728553265811, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (37/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(134953/100000:ℚ),(1978521/1000000:ℚ),(743101/1000000:ℚ),(2060337413637/10000000000000:ℚ),(279353823597/2000000000000:ℚ)⟩
private def cap_adv350B4Span17_27_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_27_0_valid : cap_adv350B4Span17_27_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_27_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_27_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_27_1_valid : cap_adv350B4Span17_27_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_27_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_27_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(4047423/100000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_27_2_valid : cap_adv350B4Span17_27_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_27_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_27_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_27_3_valid : cap_adv350B4Span17_27_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_27_3) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_27_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3963299/20000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_27_4_valid : cap_adv350B4Span17_27_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_27_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_27_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3963299/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_27_5_valid : cap_adv350B4Span17_27_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_27_5) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_27 : ChartReplay 64 26 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 6857585337835472013055214980398333955551920731843565456620094275033860632320702687090498014194736042410414273642291375192896235789950950166332664972511888982761106366805766423532428865885126620760502962575679719013047886020376085969534404865672284462192872108256726273211385771187101535650607349300501801162180201734693872696522040708877543899487888402794475870881750010647399461831181051402925327074687846206918791008136753357799009997574678891747872076761198854892850317128716978160119308024834251640317103962181389464457832474872875232039686991253086466114250923628680017539256425036848700753799317045682887968656627761730119004830798654533905408539193107302028916198805 j.val
  caps := ![cap_adv350B4Span17_27_0,cap_adv350B4Span17_27_1,cap_adv350B4Span17_27_2,cap_adv350B4Span17_27_3,cap_adv350B4Span17_27_4,cap_adv350B4Span17_27_5]
  extra := asRow 0 0

private def leaf_adv350B4Span17_27_0 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 4413326024509889118180564239513703130730461688517808545086705399801647535626478925551224585454215268499041265185164587527101829465282073291311902253403652942128885215314951580302588209137857772579377750978000306313560540598623200721282684610035840 (-2541562023730124283/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_27_1 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 4258758194089312228938880988413335480430242446968509121748148815398577840299682186270094254118882931643055569382751701520709246393244077321990213475981029608083248690279278569210506702809245616003213311605530809133806301312446385969018970638209152 (-1226274474281873067/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_27_2 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 4276619408437310369172236370566087822823487826128033100856921225854383047529936355834722067756445483466793187056851990468543928897054217981068108185640269320511464422218464864661718305482074633547240253763328794124879596489656594092588419272732802 (-2462834942240930733/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_27_3 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 4336489374181765879608640368246893314437174386649959870536503135832094234945224682021285931392138753537676837809196180749567707327016332721788704567588163248582726918739093748563094558462151868649831398489744600798817658117652388108569628495876226 (-1248656534901674991/250000000000000000:ℚ) true)

private def tree_adv350B4Span17_27 : ChartTree 26 6 :=
  .split 2 false
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv350B4Span17_27_0)
        (.leaf leaf_adv350B4Span17_27_1))
      (.leaf leaf_adv350B4Span17_27_2))
    (.leaf leaf_adv350B4Span17_27_3)

private theorem support_adv350B4Span17_27 : ∀ j, ((model_adv350B4Span17_27.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_27_0_valid : leaf_adv350B4Span17_27_0.Valid model_adv350B4Span17_27 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false) leaf_adv350B4Span17_27_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_27_1_valid : leaf_adv350B4Span17_27_1.Valid model_adv350B4Span17_27 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv350B4Span17_27_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_27_2_valid : leaf_adv350B4Span17_27_2.Valid model_adv350B4Span17_27 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_27) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv350B4Span17_27_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_27_3_valid : leaf_adv350B4Span17_27_3.Valid model_adv350B4Span17_27 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_27) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv350B4Span17_27_3 (by decide +kernel)

private theorem valid_adv350B4Span17_27 : tree_adv350B4Span17_27.Valid model_adv350B4Span17_27 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B4Span17_27_0_valid,leaf_adv350B4Span17_27_1_valid⟩,leaf_adv350B4Span17_27_2_valid⟩,leaf_adv350B4Span17_27_3_valid⟩

theorem middlePrimal_replay_adv350B4Span17_27 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_27.orders model_adv350B4Span17_27.signs := by
    simpa only [model_adv350B4Span17_27,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_27.orders model_adv350B4Span17_27.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_27.orders model_adv350B4Span17_27.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_27.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_27_0_valid
    · exact cap_adv350B4Span17_27_1_valid
    · exact cap_adv350B4Span17_27_2_valid
    · exact cap_adv350B4Span17_27_3_valid
    · exact cap_adv350B4Span17_27_4_valid
    · exact cap_adv350B4Span17_27_5_valid
  have hExtra : model_adv350B4Span17_27.extra.eval (chartPoint p X)≤model_adv350B4Span17_27.extra.bound := by
    simp only [model_adv350B4Span17_27,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_27.signs i (model_adv350B4Span17_27.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_27 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_27,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_27 valid_adv350B4Span17_27
private def model_adv350B4Span17_28 : ChartReplay 64 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 65706757571821215414460577936480645070028663028715610591836742233183115143173993698539788958453061146060581066094874568379153120883458441112364393530494523231065028667874182618421300161875160276374436714535405747661348619637323914986691660268818656987357373698595464736645112104696530769377434209181060410328041202586955702351200259787972016624428532215414239105321477036144899559939761348072133941979203181101639859020144515830467484618135 j.val
  caps := ![cap_adv350B4Span17_27_0,cap_adv350B4Span17_27_1,cap_adv350B4Span17_27_3,cap_adv350B4Span17_27_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_28_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4396860118228903335198635388419532830710351504635868215055287775024590404258733703210424611672720754961696842164651384472924484370966622340914552621558606204520801757880813901066825957295983130960023028359927557592770911299939256532701033875538176 (-1266039786977199543/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_28_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4220405546262721068384849687715004836454428336834788769502089843715302663627948366140883985320017104214246768112341924431428429997508398398552543290627490512087506071468404244021490739660331753016215366714578356622126254660782432420763892147310720 (-1215231161829397191/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_28_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4072435090997125722155809259827619988916019244227616601689786282934586510795797757346870107957194162772580005565511099065992948858947874596771964501196184950873244916642622634613527033645036120527341592101867359401725688492545089621412323854139648 (-586312132405681842273/125000000000000000000:ℚ) true)

private def tree_adv350B4Span17_28 : ChartTree 17 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B4Span17_28_0)
      (.leaf leaf_adv350B4Span17_28_1))
    (.leaf leaf_adv350B4Span17_28_2)

private theorem support_adv350B4Span17_28 : ∀ j, ((model_adv350B4Span17_28.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_28_0_valid : leaf_adv350B4Span17_28_0.Valid model_adv350B4Span17_28 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_28) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B4Span17_28_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_28_1_valid : leaf_adv350B4Span17_28_1.Valid model_adv350B4Span17_28 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_28) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B4Span17_28_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_28_2_valid : leaf_adv350B4Span17_28_2.Valid model_adv350B4Span17_28 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_28) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_28_2 (by decide +kernel)

private theorem valid_adv350B4Span17_28 : tree_adv350B4Span17_28.Valid model_adv350B4Span17_28 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B4Span17_28_0_valid,leaf_adv350B4Span17_28_1_valid⟩,leaf_adv350B4Span17_28_2_valid⟩

theorem middlePrimal_replay_adv350B4Span17_28 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_28.orders model_adv350B4Span17_28.signs := by
    simpa only [model_adv350B4Span17_28,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_28.orders model_adv350B4Span17_28.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_28.orders model_adv350B4Span17_28.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_28.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_27_0_valid
    · exact cap_adv350B4Span17_27_1_valid
    · exact cap_adv350B4Span17_27_3_valid
    · exact cap_adv350B4Span17_27_4_valid
  have hExtra : model_adv350B4Span17_28.extra.eval (chartPoint p X)≤model_adv350B4Span17_28.extra.bound := by
    simp only [model_adv350B4Span17_28,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_28.signs i (model_adv350B4Span17_28.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_28 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_28,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_28 valid_adv350B4Span17_28
private def cap_adv350B4Span17_29_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_29_3_valid : cap_adv350B4Span17_29_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_29_3) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_29 : ChartReplay 64 28 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 16929934466275543677241178629855767470349782433906754618921773385110690774703416024693297006528510082385891460837157151153243274006461861218601989138116967520527760425920389567148587543015459098832317124981227983534331329247051445242078848806655508844190652209769385546674815137695996780707947442231458593764588933702307533872942264757601301169451971226597146769653630435210773987000996536593058552861279275086466815560780509472381993980823504716993271347412401694499532696080400307114228791975934306280573294726400938475508051578002513118096527915909087841646122553011599894458877512553851421585943628277863258295013928978521546940816104219638685945091307813576656744110667553328429339375925506556177176776761871817867431319 j.val
  caps := ![cap_adv350B4Span17_27_0,cap_adv350B4Span17_27_1,cap_adv350B4Span17_27_3,cap_adv350B4Span17_29_3,cap_adv350B4Span17_27_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_29_0 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4422064535564972967589838563513494087131557692123988959512303344907160532545412421147816923724597141739801542252374445316739561555933125106544883562087776864499010823423712724872951380255491814734727815649046855005872628854844791435725588574470400 (-318324297268205463723/62500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_29_1 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4238406294022113205313091384143019474597588560162810527795200120905907665311579710056221978661556995573014690481391151963833649409210740758272639261634387489549710486094408539804429026738233573527516200553428583077229246536876170050713451167498372 (-9763314469656159/2000000000000000:ℚ) true)
private def leaf_adv350B4Span17_29_2 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4273318194307476105698244896995042388827023202651634333246805004162309634992189065290637884980883112261436699453722823109573239506352870707376650032827876305933410064491345853996714170548036641783011714379679431884988550214020949859830681305018624 (-615233455945951462869/125000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_29_3 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4349898308408453492853365885818750776183455908852762231526517378576182787496635963401276405018637509827683070786169566029016434918115085309276318479308740234917159088419662412319333403651013474195123995673777501237722503598081733663394248732876930 (-1252517529987869649/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_29_4 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4182763823381173304874128670971515316177406851628408619473917866049335650692299600097683785777034675290268217632478661364936395784878861098273236945738175834145879558533310761817009338467987715591126128830196279829318072287903119662074527299133568 (-2408785036102721949/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_29 : ChartTree 28 5 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B4Span17_29_0)
          (.leaf leaf_adv350B4Span17_29_1))
        (.leaf leaf_adv350B4Span17_29_2))
      (.leaf leaf_adv350B4Span17_29_3))
    (.leaf leaf_adv350B4Span17_29_4)

private theorem support_adv350B4Span17_29 : ∀ j, ((model_adv350B4Span17_29.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_29_0_valid : leaf_adv350B4Span17_29_0.Valid model_adv350B4Span17_29 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_29) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B4Span17_29_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_29_1_valid : leaf_adv350B4Span17_29_1.Valid model_adv350B4Span17_29 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_29) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_29_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_29_2_valid : leaf_adv350B4Span17_29_2.Valid model_adv350B4Span17_29 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_29) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350B4Span17_29_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_29_3_valid : leaf_adv350B4Span17_29_3.Valid model_adv350B4Span17_29 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_29) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B4Span17_29_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_29_4_valid : leaf_adv350B4Span17_29_4.Valid model_adv350B4Span17_29 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_29) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_29_4 (by decide +kernel)

private theorem valid_adv350B4Span17_29 : tree_adv350B4Span17_29.Valid model_adv350B4Span17_29 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B4Span17_29_0_valid,leaf_adv350B4Span17_29_1_valid⟩,leaf_adv350B4Span17_29_2_valid⟩,leaf_adv350B4Span17_29_3_valid⟩,leaf_adv350B4Span17_29_4_valid⟩

theorem middlePrimal_replay_adv350B4Span17_29 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_29.orders model_adv350B4Span17_29.signs := by
    simpa only [model_adv350B4Span17_29,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_29.orders model_adv350B4Span17_29.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_29.orders model_adv350B4Span17_29.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_29.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_27_0_valid
    · exact cap_adv350B4Span17_27_1_valid
    · exact cap_adv350B4Span17_27_3_valid
    · exact cap_adv350B4Span17_29_3_valid
    · exact cap_adv350B4Span17_27_4_valid
  have hExtra : model_adv350B4Span17_29.extra.eval (chartPoint p X)≤model_adv350B4Span17_29.extra.bound := by
    simp only [model_adv350B4Span17_29,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_29.signs i (model_adv350B4Span17_29.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_29 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_29,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_29 valid_adv350B4Span17_29
private def model_adv350B4Span17_30 : ChartReplay 64 24 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 517220593835636696789099184169437261681389830810144417433759606267297908653726237414839316763863083919467810007133060597736242476461784836090008202128459190748225001806502101234668719699981172072920886356895256209353800288508737949250204795238905798460642543108687294338541692977770056295552200964373139396627805478988840923795715001202394029349458963747073612865710707066474354116551811232176913599668240173256752524483556623216275849756432177374646941163825471840510957391759679818050480274366081264348741322679126020330009608660163016996633850239780363498579349296460768642108417797134313767402163883787000307299290517 j.val
  caps := ![cap_adv350B4Span17_27_1,cap_adv350B4Span17_27_0,cap_adv350B4Span17_27_3,cap_adv350B4Span17_29_3,cap_adv350B4Span17_27_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_30_0 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4403385786181799032849244000267100127249369379608124668444688785584183280284218974179138976898307907398787278405245455309123046308825498934149081447904084860790970920845132625712851374486673810138121013515455977028691001354967218950657388999786630 (-1267918816299080841/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_30_1 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4226745030750124972371690666992351165167787017070615299525034003283240130915140079418007274037608613699011757393772355778672771276928609706064534374643885814926449783160669000230979654775934414572735188885984683407005670711858346736882298844348546 (-2434113115248913203/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_30_2 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4252362734746376811411729694753946797488353714666120549539528353625163013339756913058678903024926713595543034244309489108083298123685048482328947882635176893466312438536871596442748565767625218979069484172775058244974052783602068085128635700912262 (-2448865887280827849/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_30_3 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4129958879397667782460653404646780610149058830703333212775773717989257850561311241707472991662611861723144540651532438971191009766109857380205607083364866068729475096991188458978263777731859904687840950367536364159184279907628652325146061326938240 (-2378375562680389683/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_30_4 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4061427371280352642566269839828791970716467687425610236935029507321155152619726553093875917856562663393112118834412566390940718517619455105404045373937424107848730546157523297906096478316157076812051678034361556537156919049255938313133984428003456 (-2338909364209755867/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_30 : ChartTree 24 5 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B4Span17_30_0)
          (.leaf leaf_adv350B4Span17_30_1))
        (.leaf leaf_adv350B4Span17_30_2))
      (.leaf leaf_adv350B4Span17_30_3))
    (.leaf leaf_adv350B4Span17_30_4)

private theorem support_adv350B4Span17_30 : ∀ j, ((model_adv350B4Span17_30.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_30_0_valid : leaf_adv350B4Span17_30_0.Valid model_adv350B4Span17_30 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_30) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B4Span17_30_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_30_1_valid : leaf_adv350B4Span17_30_1.Valid model_adv350B4Span17_30 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_30) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_30_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_30_2_valid : leaf_adv350B4Span17_30_2.Valid model_adv350B4Span17_30 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_30) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350B4Span17_30_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_30_3_valid : leaf_adv350B4Span17_30_3.Valid model_adv350B4Span17_30 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_30) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B4Span17_30_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_30_4_valid : leaf_adv350B4Span17_30_4.Valid model_adv350B4Span17_30 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_30) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_30_4 (by decide +kernel)

private theorem valid_adv350B4Span17_30 : tree_adv350B4Span17_30.Valid model_adv350B4Span17_30 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B4Span17_30_0_valid,leaf_adv350B4Span17_30_1_valid⟩,leaf_adv350B4Span17_30_2_valid⟩,leaf_adv350B4Span17_30_3_valid⟩,leaf_adv350B4Span17_30_4_valid⟩

theorem middlePrimal_replay_adv350B4Span17_30 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_30.orders model_adv350B4Span17_30.signs := by
    simpa only [model_adv350B4Span17_30,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_30.orders model_adv350B4Span17_30.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_30.orders model_adv350B4Span17_30.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_30.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_27_1_valid
    · exact cap_adv350B4Span17_27_0_valid
    · exact cap_adv350B4Span17_27_3_valid
    · exact cap_adv350B4Span17_29_3_valid
    · exact cap_adv350B4Span17_27_4_valid
  have hExtra : model_adv350B4Span17_30.extra.eval (chartPoint p X)≤model_adv350B4Span17_30.extra.bound := by
    simp only [model_adv350B4Span17_30,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_30.signs i (model_adv350B4Span17_30.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_30 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_30,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_30 valid_adv350B4Span17_30
private def cap_adv350B4Span17_31_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3841571/100000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_31_1_valid : cap_adv350B4Span17_31_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_31_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_31_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1363061561117/2000000000000:ℚ),(35791419/100000000:ℚ),(35791419/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_31_8_valid : cap_adv350B4Span17_31_8.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_31_8) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_31 : ChartReplay 64 60 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 49894389062841634567071079444824371040922141162713871062322801376039647187946939595519763210953211271955584074957555953524365729406670919642136973765960791098301947317855646104766705725742747448209654360324907579861348564510438176601278748531418172345325350551477384666992416018840618294841753917415298327738312276857285416445340860415779975448983607621715784687979455625260424180119082620885468378197586592628146042870831118596769806572976095403124843388929843982641574176963680058037441627616851721026777586339149336461134216624494437350780827447581942003786140031965743811909539482050263090906173075485855101663047079918714909297204532301234714866754125178257169655031579766652392666364491653803920999797449212531493903603721224100066882571515926120454247508303692674333769075079727095447322497472879826533033059709096141946648279329721062171994914880694814620818751342160141417340052565226249788734155001265402016400062172053593299316058745294989374049946370232446397190019594095543923495825348750763050277781779307065061308760049278801993883163740891815459335279678223525912874933597407553092325166765128079338834376572085693979304141274569592848432164586385322219849742809659785993897304327945565967898833693661743343797424120385832097835847830435722450991593317087228549445057588716919721321307904746685701801834048461449477379151117316794868956759185723219666929758785307241165486624703851422563046265735807250808883286503533235075794128280326492169175735671738713941879321586349679366404168089676886235708838447414097962937556130560988879424919 j.val
  caps := ![cap_adv350B4Span17_27_1,cap_adv350B4Span17_31_1,cap_adv350B4Span17_27_2,cap_adv350B4Span17_27_3,cap_adv350B4Span17_29_3,cap_adv350B4Span17_27_4,cap_adv350B4Span17_27_5,cap_adv350B4Span17_27_0,cap_adv350B4Span17_31_8]
  extra := asRow 0 0

private def leaf_adv350B4Span17_31_0 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 4411821970504372680245527984671862118082949557706784995223342719252359732659664257926699487015753330979283181301538339068572805379605567774766947659277328200112707576303557358161865187580560483066409145646867076537911028577718491476688744711618816 (-317586985253944317/62500000000000000:ℚ) true)
private def leaf_adv350B4Span17_31_1 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 4040058729246796911146273148954058962963594465965586357036342452615723577089229059031633246367679747793869086585944962181431605234402952031441550758908097320161510527836184934114754754402513455888167346538551300753277718527834258249392718906712194 (-2326603555578965433/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_31_2 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 4241357749957398130537367888155214483098379388886056184077877642939937671888325500711224994566585831208495025574586521689372194672974112182472703049836594379090684376190520560991751517407663890929984418750331144195945954971331389137191633111326850 (-2442528309852110097/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_31_3 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 4265955664496321450854515927417842042464458703318027417587110287780044420718091898759729044483468791625038484448838079197640387123824014718317925735922000881549130665296873625688815127943015649209293611973738696535256042836077718951558557569548546 (-2456693881017346299/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_31_4 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 4333734312109074455231953020971037382438805771902575729511386237123821365931611663313965148725146503369777519781614590088261033316114983895194465100147739468672231069822391219584656457901360387687492137229700381428751312037246137193190701691732226 (-311965814658936477/62500000000000000:ℚ) true)
private def leaf_adv350B4Span17_31_5 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 4378653521570827165653345251885999605875964613545865270432959749684967028534476938399879608762870690592443982177009957559534230836769300019369998620868215106806381234639602231455339164204672708621760914940711805880109757910902561760148355524231430 (-10086378806759733/2000000000000000:ℚ) true)
private def leaf_adv350B4Span17_31_6 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 4394959135036109858218952212359138304337354224329857423722519837848428193332170912468691075112693624130932361582545662705583472377869153712785350977277869130683238551349102549479220011811180397153639006831567488822251303911657435442562138846167298 (-632746203770256921/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_31_7 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 4251422961462242806703688620739045577292437864420168126390790984775404704426241253271178127549839809664562372084320466060566919540238400201826795512820749232092650123850916228125213510325322566796005429647657874115014590398129408096489001170665728 (-2498905320469276558161/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_31_8 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 3132795010870190633831148633006584414826849467576182226732308786218023137582487386034725614580643669991663899627909554418021663469972887764532589095216589659615050472835327237345684289482866621930839556528126167527851282709952175749480442990125186 (-489934826574439731309/100000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_31_9 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 3943795834698800877199884499833574898056704882672041319889767331710442796791968205318037997302354076290219165961685650944062803275820387960002025287879569679943457478270166150851505648388065593714710772545154215602755650055727868145001327960948998 (-2522254473071580531/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_31_10 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 3176150753275951686938550690865145030584754425063921329257339779590138448074075593372772088580224132363789369428511367580197939929969847102467676125634680191140463957930768738522973831196106987197404826560255351885523123978721927294555407849115776 (-612619517335286073363/125000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_31_11 : ReplayLeaf 60 9 := (decodeReplayLeaf 16 2288347035942282615725907085515643409139865236591541328604695589100275919776142342830847845704841028225164765466065305170429959844391635301085836591885224618644509224246627873167087711778978293613548470842681098481488542570041710520008037751750920 (-247172361613860466743/50000000000000000000:ℚ) true)

private def tree_adv350B4Span17_31 : ChartTree 60 9 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_adv350B4Span17_31_0)
              (.leaf leaf_adv350B4Span17_31_1))
            (.leaf leaf_adv350B4Span17_31_2))
          (.leaf leaf_adv350B4Span17_31_3))
        (.leaf leaf_adv350B4Span17_31_4))
      (.leaf leaf_adv350B4Span17_31_5))
    (.split 0 false
      (.split 2 true
        (.leaf leaf_adv350B4Span17_31_6)
        (.split 0 true
          (.leaf leaf_adv350B4Span17_31_7)
          (.leaf leaf_adv350B4Span17_31_8)))
      (.split 2 true
        (.leaf leaf_adv350B4Span17_31_9)
        (.split 0 true
          (.leaf leaf_adv350B4Span17_31_10)
          (.leaf leaf_adv350B4Span17_31_11))))

private theorem support_adv350B4Span17_31 : ∀ j, ((model_adv350B4Span17_31.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_31_0_valid : leaf_adv350B4Span17_31_0.Valid model_adv350B4Span17_31 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_31) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_adv350B4Span17_31_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_31_1_valid : leaf_adv350B4Span17_31_1.Valid model_adv350B4Span17_31 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_31) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B4Span17_31_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_31_2_valid : leaf_adv350B4Span17_31_2.Valid model_adv350B4Span17_31 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_31) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B4Span17_31_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_31_3_valid : leaf_adv350B4Span17_31_3.Valid model_adv350B4Span17_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B4Span17_31_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_31_4_valid : leaf_adv350B4Span17_31_4.Valid model_adv350B4Span17_31 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_31) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv350B4Span17_31_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_31_5_valid : leaf_adv350B4Span17_31_5.Valid model_adv350B4Span17_31 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_31) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) leaf_adv350B4Span17_31_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_31_6_valid : leaf_adv350B4Span17_31_6.Valid model_adv350B4Span17_31 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_31) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_adv350B4Span17_31_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_31_7_valid : leaf_adv350B4Span17_31_7.Valid model_adv350B4Span17_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_adv350B4Span17_31_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_31_8_valid : leaf_adv350B4Span17_31_8.Valid model_adv350B4Span17_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_adv350B4Span17_31_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_31_9_valid : leaf_adv350B4Span17_31_9.Valid model_adv350B4Span17_31 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_31) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_adv350B4Span17_31_9 (by decide +kernel)
private theorem leaf_adv350B4Span17_31_10_valid : leaf_adv350B4Span17_31_10.Valid model_adv350B4Span17_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) leaf_adv350B4Span17_31_10 (by decide +kernel)
private theorem leaf_adv350B4Span17_31_11_valid : leaf_adv350B4Span17_31_11.Valid model_adv350B4Span17_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true) leaf_adv350B4Span17_31_11 (by decide +kernel)

private theorem valid_adv350B4Span17_31 : tree_adv350B4Span17_31.Valid model_adv350B4Span17_31 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B4Span17_31_0_valid,leaf_adv350B4Span17_31_1_valid⟩,leaf_adv350B4Span17_31_2_valid⟩,leaf_adv350B4Span17_31_3_valid⟩,leaf_adv350B4Span17_31_4_valid⟩,leaf_adv350B4Span17_31_5_valid⟩,⟨⟨leaf_adv350B4Span17_31_6_valid,⟨leaf_adv350B4Span17_31_7_valid,leaf_adv350B4Span17_31_8_valid⟩⟩,⟨leaf_adv350B4Span17_31_9_valid,⟨leaf_adv350B4Span17_31_10_valid,leaf_adv350B4Span17_31_11_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span17_31 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_31.orders model_adv350B4Span17_31.signs := by
    simpa only [model_adv350B4Span17_31,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_31.orders model_adv350B4Span17_31.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_31.orders model_adv350B4Span17_31.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_31.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_27_1_valid
    · exact cap_adv350B4Span17_31_1_valid
    · exact cap_adv350B4Span17_27_2_valid
    · exact cap_adv350B4Span17_27_3_valid
    · exact cap_adv350B4Span17_29_3_valid
    · exact cap_adv350B4Span17_27_4_valid
    · exact cap_adv350B4Span17_27_5_valid
    · exact cap_adv350B4Span17_27_0_valid
    · exact cap_adv350B4Span17_31_8_valid
  have hExtra : model_adv350B4Span17_31.extra.eval (chartPoint p X)≤model_adv350B4Span17_31.extra.bound := by
    simp only [model_adv350B4Span17_31,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_31.signs i (model_adv350B4Span17_31.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_31 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_31,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_31 valid_adv350B4Span17_31
private def model_adv350B4Span17_32 : ChartReplay 64 35 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 240038286219294012199686323521444116576792095834278099719425734528480062160348426320183850004267938778180807233958135474903333968626668903890739444605526583017243377613038888856407124695402844329334351441768399894235172047717267380476451873268125428538641355689128120432704201092499112692908241120563299543378106874357571347961758249074091077373407253906580931391589808644330148987753066867820004520035030751361589474583878457475342269748564475269274927069972277267133931233640944509406454275010204018859829433730224587696158956301697036088050846993456177921457913458046060968368899570336532248902744963221959857092976417326762955587722890017845015660995681922318773578212726326347636419697254176657210549754753446688325956733370533791973919676413244016743331195191139268267235890991044885127281368053277518144220991536889451116698715346788833637550268575243918922392204683260250712944955831989268599190765 j.val
  caps := ![cap_adv350B4Span17_27_1,cap_adv350B4Span17_31_1,cap_adv350B4Span17_27_2,cap_adv350B4Span17_27_3,cap_adv350B4Span17_27_4,cap_adv350B4Span17_27_0,cap_adv350B4Span17_27_5,cap_adv350B4Span17_29_3]
  extra := asRow 0 0

private def leaf_adv350B4Span17_32_0 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 4420676911342718154629739337328903877809855438502691117040024271274146802553420066063162328514949511314585984025185202019009996389075182166002138144434382282428544455505912604764412726701290512137675149067717428240826351233414191905597101974073472 (-81465448576341/16000000000000:ℚ) true)
private def leaf_adv350B4Span17_32_1 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 4023389969464234771799564160179928105972892058826970297861694846011084294896053440391024525229990290332319081895935901585479388501582771279215871224342770651212453134838413978890671631085344116321505241253062949775261124355337875233275949936562306 (-2317004246299740381/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_32_2 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 4257944670281569753439229419558082900614553637105257922797931677578463674506953176854762417062047918676932339602121028169323956906591430019052922091173660741823463154561032283722419338743017466351194473796946006804943814488008324490526924438929666 (-2452080458231994303/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_32_3 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 4235629612996378617669395557003752361901562370514039605663560913129270501535600117845561532785443176279954099149518858887299429056219684855733764500896669754892426846194765957664710187148323392748129594016502827846086087101524256039245381774905474 (-2439229615915672929/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_32_4 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 4333844386441079407671280565984139751540682639247617480965130951544287067166687976831432431031826391558955587699908295761371979449742855338044029949625304692946652929120222420297644619643195375198160581435271259674338220954321596404766466791080194 (-12690031218803757/2500000000000000:ℚ) true)
private def leaf_adv350B4Span17_32_5 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 4380659421803211620498624765078734157695652482682580522550357919172231575984482158268881346517010804702164708409835421077600175037803998807452990235280461298593244591402333689944970611514215640652603079314981313430583283155453487759248039052738822 (-2522749864924386783/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_32_6 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 4356730288274360893058976250594914126066574323451404712705830547518985888922356079372476966019352398311195050051407750893975433465444870799151704355940146121785851993246568249439070450163162381294595482709894067644902824325460908702025883576815746 (-313621180846928919/62500000000000000:ℚ) true)

private def tree_adv350B4Span17_32 : ChartTree 35 8 :=
  .split 2 true
    (.split 0 false
      (.split 2 false
        (.split 1 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_adv350B4Span17_32_0)
              (.leaf leaf_adv350B4Span17_32_1))
            (.leaf leaf_adv350B4Span17_32_2))
          (.leaf leaf_adv350B4Span17_32_3))
        (.leaf leaf_adv350B4Span17_32_4))
      (.leaf leaf_adv350B4Span17_32_5))
    (.leaf leaf_adv350B4Span17_32_6)

private theorem support_adv350B4Span17_32 : ∀ j, ((model_adv350B4Span17_32.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_32_0_valid : leaf_adv350B4Span17_32_0.Valid model_adv350B4Span17_32 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_32) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false) leaf_adv350B4Span17_32_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_32_1_valid : leaf_adv350B4Span17_32_1.Valid model_adv350B4Span17_32 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_32) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B4Span17_32_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_32_2_valid : leaf_adv350B4Span17_32_2.Valid model_adv350B4Span17_32 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_32) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv350B4Span17_32_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_32_3_valid : leaf_adv350B4Span17_32_3.Valid model_adv350B4Span17_32 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_32) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B4Span17_32_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_32_4_valid : leaf_adv350B4Span17_32_4.Valid model_adv350B4Span17_32 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_32) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B4Span17_32_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_32_5_valid : leaf_adv350B4Span17_32_5.Valid model_adv350B4Span17_32 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_32) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) leaf_adv350B4Span17_32_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_32_6_valid : leaf_adv350B4Span17_32_6.Valid model_adv350B4Span17_32 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_32) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B4Span17_32_6 (by decide +kernel)

private theorem valid_adv350B4Span17_32 : tree_adv350B4Span17_32.Valid model_adv350B4Span17_32 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B4Span17_32_0_valid,leaf_adv350B4Span17_32_1_valid⟩,leaf_adv350B4Span17_32_2_valid⟩,leaf_adv350B4Span17_32_3_valid⟩,leaf_adv350B4Span17_32_4_valid⟩,leaf_adv350B4Span17_32_5_valid⟩,leaf_adv350B4Span17_32_6_valid⟩

theorem middlePrimal_replay_adv350B4Span17_32 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_32.orders model_adv350B4Span17_32.signs := by
    simpa only [model_adv350B4Span17_32,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_32.orders model_adv350B4Span17_32.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_32.orders model_adv350B4Span17_32.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_32.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_27_1_valid
    · exact cap_adv350B4Span17_31_1_valid
    · exact cap_adv350B4Span17_27_2_valid
    · exact cap_adv350B4Span17_27_3_valid
    · exact cap_adv350B4Span17_27_4_valid
    · exact cap_adv350B4Span17_27_0_valid
    · exact cap_adv350B4Span17_27_5_valid
    · exact cap_adv350B4Span17_29_3_valid
  have hExtra : model_adv350B4Span17_32.extra.eval (chartPoint p X)≤model_adv350B4Span17_32.extra.bound := by
    simp only [model_adv350B4Span17_32,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_32.signs i (model_adv350B4Span17_32.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_32 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_32,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_32 valid_adv350B4Span17_32
private def model_adv350B4Span17_33 : ChartReplay 64 16 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 817003240969892853573626557209031704457625255033532305952022975563157330947722307037664397417121649085633125652766903763291717008181886174933257169896874884240510283395724625095968839423120296864916025046096037056585497833985857908771899119482963310270588813262920345319569301347630315253951131738879134990491081032594364236778705546583870573166174811582220815350962929541217389285879970769598619019174587617278572 j.val
  caps := ![cap_adv350B4Span17_27_1,cap_adv350B4Span17_27_3,cap_adv350B4Span17_27_4,cap_adv350B4Span17_27_0]
  extra := asRow 0 0

private def leaf_adv350B4Span17_33_0 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 4411216665866069380417105066451599035400653462403009068466523170547959737400724737409697344166446254992117656649307610563453629508529482381776691672951205415167182820030478580262294754309919300959908217277209055804559070335906916521993704813355142 (-79385853028524302487/15625000000000000000:ℚ) true)
private def leaf_adv350B4Span17_33_1 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 4227581996796107960058400456188637380060941337744514138549332509197715448384859364480977124021346195560043527336654373409256420436844704883255534688009179179346213235137958354286201695019179443284986632308174238987478609693830898672073597119496324 (-2434595175175971999/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_33_2 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 4056903644426271556973456525962880030415552909783409055826904556736566120172973862409384694198662180385800888171931122314544624238037056460241030259867985554814740501090736315484587714187040231793266381057980228186609614557414908647588273837088902 (-1168152135612511510971/250000000000000000000:ℚ) true)

private def tree_adv350B4Span17_33 : ChartTree 16 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B4Span17_33_0)
      (.leaf leaf_adv350B4Span17_33_1))
    (.leaf leaf_adv350B4Span17_33_2)

private theorem support_adv350B4Span17_33 : ∀ j, ((model_adv350B4Span17_33.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_33_0_valid : leaf_adv350B4Span17_33_0.Valid model_adv350B4Span17_33 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_33) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B4Span17_33_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_33_1_valid : leaf_adv350B4Span17_33_1.Valid model_adv350B4Span17_33 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_33) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B4Span17_33_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_33_2_valid : leaf_adv350B4Span17_33_2.Valid model_adv350B4Span17_33 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_33) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_33_2 (by decide +kernel)

private theorem valid_adv350B4Span17_33 : tree_adv350B4Span17_33.Valid model_adv350B4Span17_33 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B4Span17_33_0_valid,leaf_adv350B4Span17_33_1_valid⟩,leaf_adv350B4Span17_33_2_valid⟩

theorem middlePrimal_replay_adv350B4Span17_33 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_33.orders model_adv350B4Span17_33.signs := by
    simpa only [model_adv350B4Span17_33,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_33.orders model_adv350B4Span17_33.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_33.orders model_adv350B4Span17_33.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_33.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_27_1_valid
    · exact cap_adv350B4Span17_27_3_valid
    · exact cap_adv350B4Span17_27_4_valid
    · exact cap_adv350B4Span17_27_0_valid
  have hExtra : model_adv350B4Span17_33.extra.eval (chartPoint p X)≤model_adv350B4Span17_33.extra.bound := by
    simp only [model_adv350B4Span17_33,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_33.signs i (model_adv350B4Span17_33.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_33 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_33,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_33 valid_adv350B4Span17_33
private def model_adv350B4Span17_34 : ChartReplay 64 17 3 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 63212564013909510405013750184300486548189489392047642706085626156228851108789283072110678765054125640325863321400022086849987858232890644416618271041208020694246067417520360503584608954570378313272359513047662813042427384022245434570642692907170492806185091842135030562171576913336312922357440456985188032614352470423527857430606740244793183023252905325575113754397983500278159113448661463322672449775176505739097267302196950080706908136189 j.val
  caps := ![cap_adv350B4Span17_27_1,cap_adv350B4Span17_27_3,cap_adv350B4Span17_27_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_34_0 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 4424490520706629088544561107471511634367484454695452818918724552293881495282333304372084081555660706373843214436324177141824541301087005640643195085644601617638893552558977886148848223238914292338785852724153942090887465836222360865697915935899782 (-2547991469128644201/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_34_1 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 4226645297049876454600330134150230225615551888609312868190213065011916416750899493637401699805255486128038114101967347223375964609926646165197693355378592565911770931025438067662650549188616913024032148591994712218254314927922677471170132623024260 (-486811137175394937/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_34_2 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 4056903644426271556973456527374887009768377758919906400623482430417032756317570363041457397153985433869072050273137076413516906671958919420695755448564643859085853201065061115209700452853683193335960643928564949095667629319499547969735739210768518 (-467260842418712323911/100000000000000000000:ℚ) true)

private def tree_adv350B4Span17_34 : ChartTree 17 3 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B4Span17_34_0)
      (.leaf leaf_adv350B4Span17_34_1))
    (.leaf leaf_adv350B4Span17_34_2)

private theorem support_adv350B4Span17_34 : ∀ j, ((model_adv350B4Span17_34.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_34_0_valid : leaf_adv350B4Span17_34_0.Valid model_adv350B4Span17_34 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_34) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B4Span17_34_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_34_1_valid : leaf_adv350B4Span17_34_1.Valid model_adv350B4Span17_34 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_34) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B4Span17_34_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_34_2_valid : leaf_adv350B4Span17_34_2.Valid model_adv350B4Span17_34 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_34) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_34_2 (by decide +kernel)

private theorem valid_adv350B4Span17_34 : tree_adv350B4Span17_34.Valid model_adv350B4Span17_34 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B4Span17_34_0_valid,leaf_adv350B4Span17_34_1_valid⟩,leaf_adv350B4Span17_34_2_valid⟩

theorem middlePrimal_replay_adv350B4Span17_34 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_34.orders model_adv350B4Span17_34.signs := by
    simpa only [model_adv350B4Span17_34,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_34.orders model_adv350B4Span17_34.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_34.orders model_adv350B4Span17_34.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_34.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_27_1_valid
    · exact cap_adv350B4Span17_27_3_valid
    · exact cap_adv350B4Span17_27_4_valid
  have hExtra : model_adv350B4Span17_34.extra.eval (chartPoint p X)≤model_adv350B4Span17_34.extra.bound := by
    simp only [model_adv350B4Span17_34,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_34.signs i (model_adv350B4Span17_34.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_34 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_34,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_34 valid_adv350B4Span17_34
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (37/10 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 8) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,true,false]],![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![false,false,true]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span17_27 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_28 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_29 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_30 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_31 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_32 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_33 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_34 p ha hb X h

#print axioms solution
