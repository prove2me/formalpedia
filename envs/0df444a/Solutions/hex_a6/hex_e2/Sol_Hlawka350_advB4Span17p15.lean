-- Prove2me | solution 1 for Hlawka350.advB4Span17p15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:29:28.791294+00:00
-- url     : https://prove2.me/submissions/5d0f1811-38ca-4819-99d3-2397f3782e87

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
private def cap_adv350B4Span17_42_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_42_0_valid : cap_adv350B4Span17_42_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_42_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_42_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_42_1_valid : cap_adv350B4Span17_42_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_42_1) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_42_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_42_2_valid : cap_adv350B4Span17_42_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_42_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_42_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_42_3_valid : cap_adv350B4Span17_42_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_42_3) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_42_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3963299/20000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_42_4_valid : cap_adv350B4Span17_42_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_42_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_42 : ChartReplay 64 23 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 16321006356298001896994494076942813869268770567749713667600022711227382484985377115974361318050892675470753740079526339169783815534750945548282778710008209932924159464259182766813454568152362210994713729983237755655669635739317561581741237042347840505917125245954642879729423316900348812303869656338889682607268992696499556208783495477633211467778220627721957774490379313791046435846164654225053492672662220833355360181819245343120892752937706499519134550876617811532394695190939294278450841420513358800504373293368269740731482137399814570847119744901691713231890554620019758008151333899171958167 j.val
  caps := ![cap_adv350B4Span17_42_0,cap_adv350B4Span17_42_1,cap_adv350B4Span17_42_2,cap_adv350B4Span17_42_3,cap_adv350B4Span17_42_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_42_0 : ReplayLeaf 23 5 := (decodeReplayLeaf 16 4422763661250100924573887315778405936997283070628153973791240418368018547059825462249467187632190401980170806701917856113728878415894921718571673149330469620250336893253822642887955636730412948243524749745868170657701295450102803727894425161830534 (-2546997011863152921/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_42_1 : ReplayLeaf 23 5 := (decodeReplayLeaf 16 4209497924903235882354771159798982434953776093657079697507852650657692005202404472949585403595647712737623282468877012343978831279790579328918404091675378261727745336427675053973658954112339454032295657315751611932538870936167677939958985741172868 (-2424180774497527053/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_42_2 : ReplayLeaf 23 5 := (decodeReplayLeaf 16 4259932051145744292919745227995953005036820834877315099342239096424781623434374917488842916766734943006232440568889273546405356434365467121956887926612584320628853014467194120751297800584003608849668755139345141841016612581538672753157644165914754 (-9812899704361461/2000000000000000:ℚ) true)
private def leaf_adv350B4Span17_42_3 : ReplayLeaf 23 5 := (decodeReplayLeaf 16 4106966862365951111766883243543711810726525190555948604948490782029606753941775074070292729591764211731315798038143566487114521969600953011677740833242324895497430380296867105961907779588585782989406902589644435100142703938463744648792376205652098 (-473026962879221637/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_42_4 : ReplayLeaf 23 5 := (decodeReplayLeaf 16 4044866940685394336703130006952631162135181659167296931401558818233621104223904132574859535088541636129698900031957259132202770521589036705010453327899521076975954931515418350277691609128137625321920566422046887481952053666849103863408618089525382 (-11646862525102221/2500000000000000:ℚ) true)

private def tree_adv350B4Span17_42 : ChartTree 23 5 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B4Span17_42_0)
          (.leaf leaf_adv350B4Span17_42_1))
        (.leaf leaf_adv350B4Span17_42_2))
      (.leaf leaf_adv350B4Span17_42_3))
    (.leaf leaf_adv350B4Span17_42_4)

private theorem support_adv350B4Span17_42 : ∀ j, ((model_adv350B4Span17_42.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_42_0_valid : leaf_adv350B4Span17_42_0.Valid model_adv350B4Span17_42 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_42) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B4Span17_42_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_42_1_valid : leaf_adv350B4Span17_42_1.Valid model_adv350B4Span17_42 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_42) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_42_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_42_2_valid : leaf_adv350B4Span17_42_2.Valid model_adv350B4Span17_42 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_42) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350B4Span17_42_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_42_3_valid : leaf_adv350B4Span17_42_3.Valid model_adv350B4Span17_42 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_42) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B4Span17_42_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_42_4_valid : leaf_adv350B4Span17_42_4.Valid model_adv350B4Span17_42 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_42) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_42_4 (by decide +kernel)

private theorem valid_adv350B4Span17_42 : tree_adv350B4Span17_42.Valid model_adv350B4Span17_42 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B4Span17_42_0_valid,leaf_adv350B4Span17_42_1_valid⟩,leaf_adv350B4Span17_42_2_valid⟩,leaf_adv350B4Span17_42_3_valid⟩,leaf_adv350B4Span17_42_4_valid⟩

theorem middlePrimal_replay_adv350B4Span17_42 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_42.orders model_adv350B4Span17_42.signs := by
    simpa only [model_adv350B4Span17_42,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_42.orders model_adv350B4Span17_42.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_42.orders model_adv350B4Span17_42.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_42.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_42_0_valid
    · exact cap_adv350B4Span17_42_1_valid
    · exact cap_adv350B4Span17_42_2_valid
    · exact cap_adv350B4Span17_42_3_valid
    · exact cap_adv350B4Span17_42_4_valid
  have hExtra : model_adv350B4Span17_42.extra.eval (chartPoint p X)≤model_adv350B4Span17_42.extra.bound := by
    simp only [model_adv350B4Span17_42,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_42.signs i (model_adv350B4Span17_42.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_42 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_42,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_42 valid_adv350B4Span17_42
private def cap_adv350B4Span17_43_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(4047423/100000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_43_2_valid : cap_adv350B4Span17_43_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_43_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_43_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3963299/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_43_5_valid : cap_adv350B4Span17_43_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_43_5) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_43 : ChartReplay 64 21 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 1110260754489206684909175159136991324179711080477799882989984112451246654192053435382900434465809307771189360834233836256719215718937469617656429680058804146227359834280114384331421944927258045370318980256917996058353719951591798538351064498374539979028947565415144951521228891034348017555316956725474536116638867822553268429589249567063390544047542401425897135378852690616340257595791884364848478778781543419947394064071195812078941746174243633992285777622603204324843571903243717747259539597025409002680232309320277018971710461988489521958293 j.val
  caps := ![cap_adv350B4Span17_42_2,cap_adv350B4Span17_42_0,cap_adv350B4Span17_43_2,cap_adv350B4Span17_42_1,cap_adv350B4Span17_42_3,cap_adv350B4Span17_43_5,cap_adv350B4Span17_42_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_43_0 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 4421397890403273090836986104637092912141959889086128085704225655271915019928342305170327519606065323351011470161600019386294369941047872526183019942285512819859974918722903908584601685179709961729571149798365858654327851724501755228975460900315392 (-39784539025549630929/7812500000000000000:ℚ) true)
private def leaf_adv350B4Span17_43_1 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 4257867336942306485285355187090326439887463654074804171564264051724877808528467280694952171981354747824388105020153463001948234260114718306052153958291506600942299044330251502901618052718458641550188734544964001739995744253291318227485341543022720 (-2452035957477877617/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_43_2 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 4263409524860216273466240265241387610918504848442369670617486209771127277390856221063485562105130433375001095334038047771001812744165197314146483298997139042521457054848142366516168786176780606183497100215676286652801360265399186706098888190972032 (-2455227625727638599/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_43_3 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 4264927331645501090711447432689822692497607606685191385472921330484320606208942816828736627912745961851209126695267226855769376071550242829463858472996386113829509957334175917445986304160464340994478937093372866021314341254079745908045940143624320 (-491220328095437757/100000000000000000:ℚ) true)

private def tree_adv350B4Span17_43 : ChartTree 21 7 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.leaf leaf_adv350B4Span17_43_0)
        (.leaf leaf_adv350B4Span17_43_1))
      (.leaf leaf_adv350B4Span17_43_2))
    (.leaf leaf_adv350B4Span17_43_3)

private theorem support_adv350B4Span17_43 : ∀ j, ((model_adv350B4Span17_43.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_43_0_valid : leaf_adv350B4Span17_43_0.Valid model_adv350B4Span17_43 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_43) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B4Span17_43_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_43_1_valid : leaf_adv350B4Span17_43_1.Valid model_adv350B4Span17_43 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_43) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_43_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_43_2_valid : leaf_adv350B4Span17_43_2.Valid model_adv350B4Span17_43 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_43) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv350B4Span17_43_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_43_3_valid : leaf_adv350B4Span17_43_3.Valid model_adv350B4Span17_43 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_43) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_43_3 (by decide +kernel)

private theorem valid_adv350B4Span17_43 : tree_adv350B4Span17_43.Valid model_adv350B4Span17_43 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B4Span17_43_0_valid,leaf_adv350B4Span17_43_1_valid⟩,leaf_adv350B4Span17_43_2_valid⟩,leaf_adv350B4Span17_43_3_valid⟩

theorem middlePrimal_replay_adv350B4Span17_43 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_43.orders model_adv350B4Span17_43.signs := by
    simpa only [model_adv350B4Span17_43,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_43.orders model_adv350B4Span17_43.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_43.orders model_adv350B4Span17_43.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_43.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_42_2_valid
    · exact cap_adv350B4Span17_42_0_valid
    · exact cap_adv350B4Span17_43_2_valid
    · exact cap_adv350B4Span17_42_1_valid
    · exact cap_adv350B4Span17_42_3_valid
    · exact cap_adv350B4Span17_43_5_valid
    · exact cap_adv350B4Span17_42_4_valid
  have hExtra : model_adv350B4Span17_43.extra.eval (chartPoint p X)≤model_adv350B4Span17_43.extra.bound := by
    simp only [model_adv350B4Span17_43,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_43.signs i (model_adv350B4Span17_43.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_43 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_43,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_43 valid_adv350B4Span17_43
private def model_adv350B4Span17_44 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 2506750029438831687850934604093654090541707886314518293412530052167989505706526450730499492306939714191857878640305042474464118904085251089436172029390389990624348738954291868569837534396629492334282879156818760103773131098594418211999324537786065043573158802163084738276645640374554863933363739784256041265098397519724111021080230521503138702545457976732671808585362221249927716394351580941960665785165930746249949889906633883171679411684807360156481466800946449813 j.val
  caps := ![cap_adv350B4Span17_42_0,cap_adv350B4Span17_42_2,cap_adv350B4Span17_42_1,cap_adv350B4Span17_42_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_44_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4406617975943480757954233768039558506720983447068970681474479436957467618579152557580804493388352856853456454437172334736457820853475482618657185572036196516361272008016327258987195348723341582465483778516316921549009494353935619778301374199136768 (-634424742970674687/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_44_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4227449704431637185575407939495328356920490354676925705160390391360783100243247635679890624755252304462372962120754272018748182882341850717725301508941416607829025029366546527785297158595707947786943327886994382866716275279787901111349950062338178 (-486903775889204583/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_44_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4189309313048848844025404165369252057627618385223691857076111753890460402182418486326888366774023481981178132419170073057545584194964874484225103530025030207051067688766017796522790648095009108521430494978727981234703584382865717507297704892969090 (-150784656377798427627/31250000000000000000:ℚ) true)

private def tree_adv350B4Span17_44 : ChartTree 18 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B4Span17_44_0)
      (.leaf leaf_adv350B4Span17_44_1))
    (.leaf leaf_adv350B4Span17_44_2)

private theorem support_adv350B4Span17_44 : ∀ j, ((model_adv350B4Span17_44.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_44_0_valid : leaf_adv350B4Span17_44_0.Valid model_adv350B4Span17_44 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_44) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B4Span17_44_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_44_1_valid : leaf_adv350B4Span17_44_1.Valid model_adv350B4Span17_44 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_44) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B4Span17_44_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_44_2_valid : leaf_adv350B4Span17_44_2.Valid model_adv350B4Span17_44 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_44) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_44_2 (by decide +kernel)

private theorem valid_adv350B4Span17_44 : tree_adv350B4Span17_44.Valid model_adv350B4Span17_44 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B4Span17_44_0_valid,leaf_adv350B4Span17_44_1_valid⟩,leaf_adv350B4Span17_44_2_valid⟩

theorem middlePrimal_replay_adv350B4Span17_44 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_44.orders model_adv350B4Span17_44.signs := by
    simpa only [model_adv350B4Span17_44,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_44.orders model_adv350B4Span17_44.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_44.orders model_adv350B4Span17_44.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_44.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_42_0_valid
    · exact cap_adv350B4Span17_42_2_valid
    · exact cap_adv350B4Span17_42_1_valid
    · exact cap_adv350B4Span17_42_4_valid
  have hExtra : model_adv350B4Span17_44.extra.eval (chartPoint p X)≤model_adv350B4Span17_44.extra.bound := by
    simp only [model_adv350B4Span17_44,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_44.signs i (model_adv350B4Span17_44.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_44 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_44,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_44 valid_adv350B4Span17_44
private def cap_adv350B4Span17_45_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(127741/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_45_1_valid : cap_adv350B4Span17_45_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_45_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_45_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127741/20000000:ℚ),(127741/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_45_2_valid : cap_adv350B4Span17_45_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_45_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_45_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9829564111137/10000000000000:ℚ),(7456141/100000000:ℚ),(635967/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_45_3_valid : cap_adv350B4Span17_45_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_45_3) (p:=(37/10:ℚ)) (caps:=![⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_45_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(307173878493/312500000000:ℚ),(4030653/100000000:ℚ),(7456141/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_45_4_valid : cap_adv350B4Span17_45_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_45_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_45_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3841571/100000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_45_6_valid : cap_adv350B4Span17_45_6.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_45_6) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_45_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1363061561117/2000000000000:ℚ),(35791419/100000000:ℚ),(35791419/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_45_9_valid : cap_adv350B4Span17_45_9.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_45_9) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_45 : ChartReplay 64 87 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 30434532574748040660464131887614808341695287060658101705886781756141822453571632269286862689163141156819961394924952326558117701309041568940601937852296454873453089860769617919078696265733448555251792770482438444429738666682069227993394750200790429301635272170050528852943433636147596230423104667952891304667615645988848215342817923533793811418494314845451675208396759503523686020780233742749544031119546284746049383249389943087461068085653049546592067996612746525805031330180210198419206980503962668052520658949646666602118580683280270722391836419509392917849609513297654614260237405461575835942187720222194694695298298427947964711129421323974756677259602065427865941181029127378696399316168345326115442319651402610475768928057859239316623861252327328107336887528644307315969103455271246215870658685239361862587398171479545096869637933012735303399275731945771046804334863851167502485583366081126891013420293128206558689993516135504624579195029771889613261813444063606736977011853289479669562510946434611196152036798717060473925138561357060474304126676347676766557854417660770334813538010281537915704972132579474778472322656499913581041540582864605148092584316722547925080687424420804244199921014469463433420559133758222651412015586717161876303290954507135631637425955171737346929172917046830372412859642018530054739148824689519037167670204219961942123852665836480031929578293666961948402388616603187943271079454245254021698091668361978655581416994769795267942614914624869812738741380115521303854116911073632739326264423340675740882699520510375931143702938345711898699846151320921881140028167790884708187119214247020808267673406386261640145294871643080811120749065650724852155446218964303735091223554719793860965510955830968755023229407619865649283353596843009514163936263823084907931658062811739307581287152991487794509242296781351691666349534723177236838794624918869069620195395252707106124635507691545145350256239162681911098749659875181357199476889288070016553718598318331028089671986225762805381643554892690532893533537598423926520478364988327484500273328948229097584855452910206331420317734185248698575508756996477643316436326808704856927954397632582497897318894361163881910480715059325388223817969964730723346683856069131855817664263479460522993 j.val
  caps := ![cap_adv350B4Span17_42_2,cap_adv350B4Span17_45_1,cap_adv350B4Span17_45_2,cap_adv350B4Span17_45_3,cap_adv350B4Span17_45_4,cap_adv350B4Span17_42_0,cap_adv350B4Span17_45_6,cap_adv350B4Span17_43_2,cap_adv350B4Span17_42_1,cap_adv350B4Span17_45_9,cap_adv350B4Span17_43_5]
  extra := asRow 0 0

private def leaf_adv350B4Span17_45_0 : ReplayLeaf 87 11 := (decodeReplayLeaf 16 4420582022371706231772360397860539527725869613475143794595003705916006204526693696002786708217398699541499952179811116238605437485689149946795577248129043239583888999238253558155370522939232625437164184403300506356640010126544977411944836983664896 (-1272870308571750297693/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_45_1 : ReplayLeaf 87 11 := (decodeReplayLeaf 16 4398996826150669712253446313783508431763350021152223960387231616342724202814437635186470376305313619536675433520900085961308877728719426809242129342248904833384448135517321694691026484822679306421980849812781100195457700538036659935631068465377536 (-506662019662014749979/100000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_45_2 : ReplayLeaf 87 11 := (decodeReplayLeaf 16 4380423045900952355436287363729886797705633110209998128717709432969548826005908351325233240260998497712638153204827144321777999089880768131686749860654737889929400265545864112039842951010993354211262886605855413121438565676404965540073293602967682 (-252261376315200597/50000000000000000:ℚ) true)
private def leaf_adv350B4Span17_45_3 : ReplayLeaf 87 11 := (decodeReplayLeaf 16 4393940465596831373955944896890046330369165718183422628933786002500201688987190924504797716164500935958644438464085864013642408304159631963261229965866556399056331957293795944824139553466600295076439876297214656666479637513565420168338012217442434 (-1265199088258380957/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_45_4 : ReplayLeaf 87 11 := (decodeReplayLeaf 16 4216722067367976712120849795910980544436082759744216603761588067992536701183918263631081787364067622955671337006472732487427337768904969371941420420226425802953361538561719818058464862961390907016521589541289364386456452545749911132264824010973440 (-607085251538210533443/125000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_45_5 : ReplayLeaf 87 11 := (decodeReplayLeaf 16 4340374482372310904859699085699571427103182971129303865773995999731584443245742203940226822957111697391453623192124434998707132828018562188086582287678122541078835429938019591668897930061945617073592582891809833269959453584132093457811655392460930 (-2499550415934434733/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_45_6 : ReplayLeaf 87 11 := (decodeReplayLeaf 16 4353365181021855237603643673022631350782203508573812676552505880602286514530153440763464786465241698865541925997664220668953622936204736552153483586066601472760920947070156490037507259287363949870575434760626176813206148742866269360992438528938114 (-50140631384110179/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_45_7 : ReplayLeaf 87 11 := (decodeReplayLeaf 16 3794696453333401490809754343172618012940295421596812971464499363039743398288878447338813257504850812533877014192944629267974932185233572072182736223363897980997830147546852411673791322526707248328654356224653467250298823514598205603874188602540553 (-636851949511374909/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_45_8 : ReplayLeaf 87 11 := (decodeReplayLeaf 16 4373917772695324640341101496252605308238922960968349784187146292152484139719146260309125493247520612505104789096583634257650542079955771899497942726638655815386029883597428329024042085913042809324547758065499029275947335060859463294556574658494983 (-1268024101579451994813/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_45_9 : ReplayLeaf 87 11 := (decodeReplayLeaf 16 4083904388384854805320134770707039929491984807243865585988436662179679764242915384035578967153003234984415836381701862081783163890014434488048832819432200384189781922738710118635409308613085685345100408730433620279948989727599443747573829181395074 (-2454335263819221297/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_45_10 : ReplayLeaf 87 11 := (decodeReplayLeaf 16 3731776548206119280919369897563981274031995799399651053896067961622334391322205012710367660460825126893388025579479573714957879839927601543934403098746476996143077340355547447591929652208008835932078977686273448802644994577614937931619677014532352 (-122150138797886476239/25000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_45_11 : ReplayLeaf 87 11 := (decodeReplayLeaf 16 3758631090738876004302637040639239172843746923968681850965779782289919018870601671457068174553186195265599729564509286714228389999994232212383365610798179796818464172038784560270583960863758768656242885300414202874117442024684119707879931832861192 (-2533052529682203351/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_45_12 : ReplayLeaf 87 11 := (decodeReplayLeaf 16 3105895589474668756964304595193617260263525222673162439929411675294581335338098517775453309539475258012111865474070698534762989151527869790838984626866770412698692260067471328058244565843832781449081784235864399605359134184443111915559419744096777 (-1248715534506446366523/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_45_13 : ReplayLeaf 87 11 := (decodeReplayLeaf 16 2474696785045269935328095317083393226397629319379851148745488977015811972243885493347151970769124537936286548164876914879815020832996436178782976542953259069221894381710085303306289779587551761343716639969166227048667113091806938643883368233730569 (-1244765644502733376701/250000000000000000000:ℚ) true)

private def tree_adv350B4Span17_45 : ChartTree 87 11 :=
  .split 2 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 2 true
            (.split 1 true
              (.split 2 false
                (.leaf leaf_adv350B4Span17_45_0)
                (.leaf leaf_adv350B4Span17_45_1))
              (.leaf leaf_adv350B4Span17_45_2))
            (.leaf leaf_adv350B4Span17_45_3))
          (.leaf leaf_adv350B4Span17_45_4))
        (.leaf leaf_adv350B4Span17_45_5))
      (.split 1 true
        (.leaf leaf_adv350B4Span17_45_6)
        (.leaf leaf_adv350B4Span17_45_7)))
    (.split 1 false
      (.split 2 true
        (.leaf leaf_adv350B4Span17_45_8)
        (.split 1 true
          (.leaf leaf_adv350B4Span17_45_9)
          (.leaf leaf_adv350B4Span17_45_10)))
      (.split 1 true
        (.leaf leaf_adv350B4Span17_45_11)
        (.split 2 true
          (.leaf leaf_adv350B4Span17_45_12)
          (.leaf leaf_adv350B4Span17_45_13))))

private theorem support_adv350B4Span17_45 : ∀ j, ((model_adv350B4Span17_45.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_45_0_valid : leaf_adv350B4Span17_45_0.Valid model_adv350B4Span17_45 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_45) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv350B4Span17_45_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_45_1_valid : leaf_adv350B4Span17_45_1.Valid model_adv350B4Span17_45 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_45) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B4Span17_45_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_45_2_valid : leaf_adv350B4Span17_45_2.Valid model_adv350B4Span17_45 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_45) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true true) leaf_adv350B4Span17_45_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_45_3_valid : leaf_adv350B4Span17_45_3.Valid model_adv350B4Span17_45 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_45) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true true) leaf_adv350B4Span17_45_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_45_4_valid : leaf_adv350B4Span17_45_4.Valid model_adv350B4Span17_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B4Span17_45_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_45_5_valid : leaf_adv350B4Span17_45_5.Valid model_adv350B4Span17_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B4Span17_45_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_45_6_valid : leaf_adv350B4Span17_45_6.Valid model_adv350B4Span17_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350B4Span17_45_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_45_7_valid : leaf_adv350B4Span17_45_7.Valid model_adv350B4Span17_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true) leaf_adv350B4Span17_45_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_45_8_valid : leaf_adv350B4Span17_45_8.Valid model_adv350B4Span17_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) leaf_adv350B4Span17_45_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_45_9_valid : leaf_adv350B4Span17_45_9.Valid model_adv350B4Span17_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv350B4Span17_45_9 (by decide +kernel)
private theorem leaf_adv350B4Span17_45_10_valid : leaf_adv350B4Span17_45_10.Valid model_adv350B4Span17_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv350B4Span17_45_10 (by decide +kernel)
private theorem leaf_adv350B4Span17_45_11_valid : leaf_adv350B4Span17_45_11.Valid model_adv350B4Span17_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv350B4Span17_45_11 (by decide +kernel)
private theorem leaf_adv350B4Span17_45_12_valid : leaf_adv350B4Span17_45_12.Valid model_adv350B4Span17_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B4Span17_45_12 (by decide +kernel)
private theorem leaf_adv350B4Span17_45_13_valid : leaf_adv350B4Span17_45_13.Valid model_adv350B4Span17_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B4Span17_45_13 (by decide +kernel)

private theorem valid_adv350B4Span17_45 : tree_adv350B4Span17_45.Valid model_adv350B4Span17_45 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv350B4Span17_45_0_valid,leaf_adv350B4Span17_45_1_valid⟩,leaf_adv350B4Span17_45_2_valid⟩,leaf_adv350B4Span17_45_3_valid⟩,leaf_adv350B4Span17_45_4_valid⟩,leaf_adv350B4Span17_45_5_valid⟩,⟨leaf_adv350B4Span17_45_6_valid,leaf_adv350B4Span17_45_7_valid⟩⟩,⟨⟨leaf_adv350B4Span17_45_8_valid,⟨leaf_adv350B4Span17_45_9_valid,leaf_adv350B4Span17_45_10_valid⟩⟩,⟨leaf_adv350B4Span17_45_11_valid,⟨leaf_adv350B4Span17_45_12_valid,leaf_adv350B4Span17_45_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span17_45 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_45.orders model_adv350B4Span17_45.signs := by
    simpa only [model_adv350B4Span17_45,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_45.orders model_adv350B4Span17_45.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_45.orders model_adv350B4Span17_45.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_45.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_42_2_valid
    · exact cap_adv350B4Span17_45_1_valid
    · exact cap_adv350B4Span17_45_2_valid
    · exact cap_adv350B4Span17_45_3_valid
    · exact cap_adv350B4Span17_45_4_valid
    · exact cap_adv350B4Span17_42_0_valid
    · exact cap_adv350B4Span17_45_6_valid
    · exact cap_adv350B4Span17_43_2_valid
    · exact cap_adv350B4Span17_42_1_valid
    · exact cap_adv350B4Span17_45_9_valid
    · exact cap_adv350B4Span17_43_5_valid
  have hExtra : model_adv350B4Span17_45.extra.eval (chartPoint p X)≤model_adv350B4Span17_45.extra.bound := by
    simp only [model_adv350B4Span17_45,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_45.signs i (model_adv350B4Span17_45.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_45 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_45,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_45 valid_adv350B4Span17_45
private def model_adv350B4Span17_46 : ChartReplay 64 35 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 236785903317528268506292276706927087677929069402812814147741615265279044158925969791511306120111307206895838346792645205288374370365308789831310642536374398855547957294319932160017572478667406333324179555247501939457208157098301130216843554940111168749532656557829132921381332213172340475203583729347954412957825934138948392583461081649304726782776714415612931657938258934610704551579550309468283795050551617119407484695612674776809993442358291292252273177052400981329202362521409865903423071417780496291709444192397673007702013588884635431360929346949908012437303545250073879441427417639991092898917620026528532379530586844870024119468997171581715235353830543533503013406505773885339616796232084918627010892573631457477073950306035610033672863033940661606471615031328655769628509070628270561960997895847214530879085107661353008635447187601097998111731726685657306165912857664561130810497740110197233716531 j.val
  caps := ![cap_adv350B4Span17_42_0,cap_adv350B4Span17_42_2,cap_adv350B4Span17_42_1,cap_adv350B4Span17_42_3,cap_adv350B4Span17_42_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_46_0 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 4425352830416844002241150783371730257330071588577747839043973926663184138538814285325294190097047887998626747015222883334997186301265817288547199223954124239699633496870153379282640640487951699877023555738406142635647108068291716692783130032112128 (-1274244057294460773/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_46_1 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 4257678913440715688930915931695441543062401737474611309959385606928494941015496048211211320665439975326428215474719005630613085371470924906607944577746790237868813544458469462466722687378964168551083290891128263002062714886567266838397059430019329 (-612981857528664006627/125000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_46_2 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 4352164730048486105458567048206120266139605590771983829839136249103128693267726050217855355364842577754901685418363164883575824574497058364281649473275609562518529168840078097852197444018122930400596132627227992095478861208815009104299378698519043 (-626585064663714933/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_46_3 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 4405721075908396168358030419576917973700524743285679186257171999871103330228711861279171456288209776284524952504877666923058426354476650407499826289808080649955390453224045120848592391348779132626277571457891570203360855833576961213971896028139654 (-2537182455101805483/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_46_4 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 4241658227357779851386204671305948934056416948999464325505591581132577128369435389187597415386624191011012674136971803651113517726237641399119588839135364480774763154138780662019562555000085733226001862088130415704734037622829508260609366045692032 (-1221350689505384217/250000000000000000:ℚ) true)

private def tree_adv350B4Span17_46 : ChartTree 35 5 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B4Span17_46_0)
          (.leaf leaf_adv350B4Span17_46_1))
        (.leaf leaf_adv350B4Span17_46_2))
      (.leaf leaf_adv350B4Span17_46_3))
    (.leaf leaf_adv350B4Span17_46_4)

private theorem support_adv350B4Span17_46 : ∀ j, ((model_adv350B4Span17_46.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_46_0_valid : leaf_adv350B4Span17_46_0.Valid model_adv350B4Span17_46 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B4Span17_46_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_46_1_valid : leaf_adv350B4Span17_46_1.Valid model_adv350B4Span17_46 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_46_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_46_2_valid : leaf_adv350B4Span17_46_2.Valid model_adv350B4Span17_46 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_46) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B4Span17_46_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_46_3_valid : leaf_adv350B4Span17_46_3.Valid model_adv350B4Span17_46 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_46) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350B4Span17_46_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_46_4_valid : leaf_adv350B4Span17_46_4.Valid model_adv350B4Span17_46 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_46) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B4Span17_46_4 (by decide +kernel)

private theorem valid_adv350B4Span17_46 : tree_adv350B4Span17_46.Valid model_adv350B4Span17_46 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B4Span17_46_0_valid,leaf_adv350B4Span17_46_1_valid⟩,leaf_adv350B4Span17_46_2_valid⟩,leaf_adv350B4Span17_46_3_valid⟩,leaf_adv350B4Span17_46_4_valid⟩

theorem middlePrimal_replay_adv350B4Span17_46 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_46.orders model_adv350B4Span17_46.signs := by
    simpa only [model_adv350B4Span17_46,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_46.orders model_adv350B4Span17_46.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_46.orders model_adv350B4Span17_46.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_46.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_42_0_valid
    · exact cap_adv350B4Span17_42_2_valid
    · exact cap_adv350B4Span17_42_1_valid
    · exact cap_adv350B4Span17_42_3_valid
    · exact cap_adv350B4Span17_42_4_valid
  have hExtra : model_adv350B4Span17_46.extra.eval (chartPoint p X)≤model_adv350B4Span17_46.extra.bound := by
    simp only [model_adv350B4Span17_46,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_46.signs i (model_adv350B4Span17_46.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_46 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_46,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_46 valid_adv350B4Span17_46
private def model_adv350B4Span17_47 : ChartReplay 64 47 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 16947998139093538341346426344485067464035205298249564356667321277363048866561298846326676693381532787440854143938049395185960932914513702464250534211486113699975713071346168422218597463889521043589594954158653483910088301772444411145204911652800614172801235950358043651484911284699749487705253190381567336846546700810473447489403310662136963006275441414253215889116996207948606940688553102796420428740628146749347534713769561018887714703386122208012572225810216959186816742323455266540705886714327941636796807373952174124873669093115110911756746943725882547040924750492836535951694757306359512486305098958459149430298387123638651907937689193194611354009620888087136372523879137576033956586820182603733525802259054939807171893969677793440656778730465552491184575849117931968971233381528748562059058701034635954501299297395770545718612114830782866405296884380755230803503334591873038771756865190399330983262176492575710615680063920024988362550217573315151513698159395329419084212700960859162242556272079921986813748807779373217236149074202575516370331849742494562166944482061557665419344722860781638277218030431395771099920119159938155860987926188124015771575177165512359556439928924508085741338223593216137296140597868 j.val
  caps := ![cap_adv350B4Span17_42_0,cap_adv350B4Span17_43_2,cap_adv350B4Span17_42_1,cap_adv350B4Span17_42_3,cap_adv350B4Span17_43_5,cap_adv350B4Span17_45_6,cap_adv350B4Span17_45_9,cap_adv350B4Span17_42_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_47_0 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 4403830407300428920658419247884204878647047370168858776693060404962642495588620907283248647149076405058805286028691808232166409402556418418423071355814540881019148067542637007000158079797521812033038204060651668555536202418619308184014223277219970 (-507218727308733471/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_47_1 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 4207592044887343962204452319096552097769425911981410484610016437167873746702339713664003791217622249349677137959338713209906969978068011802899282889079105124739254114526634593715580999909413448511572653548287499041943135149743121052980743661322496 (-302885403259531083/62500000000000000:ℚ) true)
private def leaf_adv350B4Span17_47_2 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 4365506046441315020987249752345931634271998178103685476463074279698938068583597993089155344646822547320262780127364903610770537504046109786349766386236296958710709656621430670641443334001783827443483598606249368620367415239112106581331532052340867 (-502804649556769272159/100000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_47_3 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 4355991362878086302147443874073989089330728093230213477971784735697209694329290891681085013395511022265789620052404955190348120260108260280567464507505638301233635393524673580044168697778299489166250838131588389505551718465121056253759059160526979 (-50346025586452437/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_47_4 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3368691571451347772818947697467555225296868123481522223043420149971508137830582560840818477106610888033940990550768540053379797380789209299018736684220910684511851499643084000647851714383603385197608680216747822038596163798425455660454726613295235 (-2481389144465411503317/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_47_5 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 4419618963130919708940664859828837088559545438735260220440119745274361287397106508370578539717473445611559950737490930842975091519348298082471577621704472253674457645910665482608971834214922082534339824168656815773876942918856007192679005315682433 (-509037214321880532621/100000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_47_6 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3188527265283592561587866869330406671115906834699578901151173767685925754900673305684961242070648442419756765896919239024472080014244518789126595870291702275571953952901247373672895468875356656615617959519036190692057520388042026188297807133561094 (-1264257234581656811349/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_47_7 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 2465775294297254035853889357351953814670390647691966992439010939227133824374531346663245709996879835988010381050785657669328371514727192034609355211685488672056963409224381152094335427019715076393576085895883893814121885898043343351977318686085382 (-2526297321750136376133/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_47_8 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3515396380274333643164534118930971117417829934607813449622019994031860410238774514258041197786605324322873913308526142053399407115977322186746931216339950415386615031900700227932711217724943823244608851400551959630449898959171214264922943020368010 (-2548420490611857603/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_47 : ChartTree 47 8 :=
  .split 2 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.leaf leaf_adv350B4Span17_47_0)
            (.leaf leaf_adv350B4Span17_47_1))
          (.leaf leaf_adv350B4Span17_47_2))
        (.split 2 false
          (.leaf leaf_adv350B4Span17_47_3)
          (.leaf leaf_adv350B4Span17_47_4)))
      (.split 0 false
        (.leaf leaf_adv350B4Span17_47_5)
        (.split 2 false
          (.leaf leaf_adv350B4Span17_47_6)
          (.leaf leaf_adv350B4Span17_47_7))))
    (.leaf leaf_adv350B4Span17_47_8)

private theorem support_adv350B4Span17_47 : ∀ j, ((model_adv350B4Span17_47.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_47_0_valid : leaf_adv350B4Span17_47_0.Valid model_adv350B4Span17_47 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_47) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_adv350B4Span17_47_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_47_1_valid : leaf_adv350B4Span17_47_1.Valid model_adv350B4Span17_47 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_47) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_adv350B4Span17_47_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_47_2_valid : leaf_adv350B4Span17_47_2.Valid model_adv350B4Span17_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B4Span17_47_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_47_3_valid : leaf_adv350B4Span17_47_3.Valid model_adv350B4Span17_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_adv350B4Span17_47_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_47_4_valid : leaf_adv350B4Span17_47_4.Valid model_adv350B4Span17_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_adv350B4Span17_47_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_47_5_valid : leaf_adv350B4Span17_47_5.Valid model_adv350B4Span17_47 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_47) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false) leaf_adv350B4Span17_47_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_47_6_valid : leaf_adv350B4Span17_47_6.Valid model_adv350B4Span17_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false) leaf_adv350B4Span17_47_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_47_7_valid : leaf_adv350B4Span17_47_7.Valid model_adv350B4Span17_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true) leaf_adv350B4Span17_47_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_47_8_valid : leaf_adv350B4Span17_47_8.Valid model_adv350B4Span17_47 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_47) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B4Span17_47_8 (by decide +kernel)

private theorem valid_adv350B4Span17_47 : tree_adv350B4Span17_47.Valid model_adv350B4Span17_47 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B4Span17_47_0_valid,leaf_adv350B4Span17_47_1_valid⟩,leaf_adv350B4Span17_47_2_valid⟩,⟨leaf_adv350B4Span17_47_3_valid,leaf_adv350B4Span17_47_4_valid⟩⟩,⟨leaf_adv350B4Span17_47_5_valid,⟨leaf_adv350B4Span17_47_6_valid,leaf_adv350B4Span17_47_7_valid⟩⟩⟩,leaf_adv350B4Span17_47_8_valid⟩

theorem middlePrimal_replay_adv350B4Span17_47 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_47.orders model_adv350B4Span17_47.signs := by
    simpa only [model_adv350B4Span17_47,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_47.orders model_adv350B4Span17_47.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_47.orders model_adv350B4Span17_47.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_47.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_42_0_valid
    · exact cap_adv350B4Span17_43_2_valid
    · exact cap_adv350B4Span17_42_1_valid
    · exact cap_adv350B4Span17_42_3_valid
    · exact cap_adv350B4Span17_43_5_valid
    · exact cap_adv350B4Span17_45_6_valid
    · exact cap_adv350B4Span17_45_9_valid
    · exact cap_adv350B4Span17_42_4_valid
  have hExtra : model_adv350B4Span17_47.extra.eval (chartPoint p X)≤model_adv350B4Span17_47.extra.bound := by
    simp only [model_adv350B4Span17_47,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_47.signs i (model_adv350B4Span17_47.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_47 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_47,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_47 valid_adv350B4Span17_47
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (37/10 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![false,false,true],![true,true,true]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span17_42 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_43 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_44 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_45 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_46 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_47 p ha hb X h

#print axioms solution
