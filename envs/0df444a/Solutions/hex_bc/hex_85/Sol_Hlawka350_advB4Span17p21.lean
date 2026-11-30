-- Prove2me | solution 1 for Hlawka350.advB4Span17p21
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:35:08.816293+00:00
-- url     : https://prove2.me/submissions/9326d100-0a9c-4fee-b610-7c4e38eecb8a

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
private def cap_adv350B4Span17_70_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(4047423/100000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_70_0_valid : cap_adv350B4Span17_70_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_70_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_70_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_70_1_valid : cap_adv350B4Span17_70_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_70_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_70_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_70_2_valid : cap_adv350B4Span17_70_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_70_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_70_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_70_3_valid : cap_adv350B4Span17_70_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_70_3) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_70_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3963299/20000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_70_4_valid : cap_adv350B4Span17_70_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_70_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_70_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3963299/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_70_5_valid : cap_adv350B4Span17_70_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_70_5) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_70 : ChartReplay 64 26 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 3474461404830953684999754609997018188689801353407856322764265822456826188631192955104871976650091728157224031024690121785679768593707246962696996755233239876315495218888263124254509490062175817760895952694636338363649021039752228988417859495461648243870212388298470344398313262900308123721590218423296547609186618729468889027447367521321350607240501333318893579760150839388347086519956030070358147525104453527446363929108583821470731472284216914836716602428639810306515162206718303376678313130416407260397135604168903523871146413051907126527096949089632254322756078637371441451187828533934319905489712083180973037333404018820460602409752056196206905255024314935104495324565 j.val
  caps := ![cap_adv350B4Span17_70_0,cap_adv350B4Span17_70_1,cap_adv350B4Span17_70_2,cap_adv350B4Span17_70_3,cap_adv350B4Span17_70_4,cap_adv350B4Span17_70_5]
  extra := asRow 0 0

private def leaf_adv350B4Span17_70_0 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 4413326024509889118180541105191353393011442468551584247540067722620324914218539527701170407150199703875812597128372428910143779187239705240236608734271967856242252733420589982015084468097093834568529856822928936625324069950737693623608797288366336 (-1270781016577189857/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_70_1 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 4258758194089312228938880988413335480430242446947535102032064579242437612444967481192909347256233073698066778437583965410524030514783420871401020090058674282565128667706816562620697192798485042819204932035544638765937460815082656277696675810803968 (-1226274474281873067/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_70_2 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 4276619408437310369172236370566087822823487826128033100856921231904043131837395678100991296427602588686744210289378951184383812091622159103393565784450317497336473994312213823631652756719048133065210456817812308101051588007168879531085598889771264 (-2462834942240930733/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_70_3 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 4336489374181765805970785239818993933747282077563707276404654508957993755379141572725204826576418858721117306992308990706783984239735652915820958486800173144316120906393234939911040352795806275262181622129229209462447965815893046686686540279693440 (-1248656527015686849/250000000000000000:ℚ) true)

private def tree_adv350B4Span17_70 : ChartTree 26 6 :=
  .split 0 false
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv350B4Span17_70_0)
        (.leaf leaf_adv350B4Span17_70_1))
      (.leaf leaf_adv350B4Span17_70_2))
    (.leaf leaf_adv350B4Span17_70_3)

private theorem support_adv350B4Span17_70 : ∀ j, ((model_adv350B4Span17_70.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_70_0_valid : leaf_adv350B4Span17_70_0.Valid model_adv350B4Span17_70 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_70) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_adv350B4Span17_70_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_70_1_valid : leaf_adv350B4Span17_70_1.Valid model_adv350B4Span17_70 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_70) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv350B4Span17_70_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_70_2_valid : leaf_adv350B4Span17_70_2.Valid model_adv350B4Span17_70 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_70) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) leaf_adv350B4Span17_70_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_70_3_valid : leaf_adv350B4Span17_70_3.Valid model_adv350B4Span17_70 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_70) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_adv350B4Span17_70_3 (by decide +kernel)

private theorem valid_adv350B4Span17_70 : tree_adv350B4Span17_70.Valid model_adv350B4Span17_70 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B4Span17_70_0_valid,leaf_adv350B4Span17_70_1_valid⟩,leaf_adv350B4Span17_70_2_valid⟩,leaf_adv350B4Span17_70_3_valid⟩

theorem middlePrimal_replay_adv350B4Span17_70 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_70.orders model_adv350B4Span17_70.signs := by
    simpa only [model_adv350B4Span17_70,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_70.orders model_adv350B4Span17_70.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_70.orders model_adv350B4Span17_70.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_70.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_70_0_valid
    · exact cap_adv350B4Span17_70_1_valid
    · exact cap_adv350B4Span17_70_2_valid
    · exact cap_adv350B4Span17_70_3_valid
    · exact cap_adv350B4Span17_70_4_valid
    · exact cap_adv350B4Span17_70_5_valid
  have hExtra : model_adv350B4Span17_70.extra.eval (chartPoint p X)≤model_adv350B4Span17_70.extra.bound := by
    simp only [model_adv350B4Span17_70,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_70.signs i (model_adv350B4Span17_70.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_70 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_70,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_70 valid_adv350B4Span17_70

private def model_adv350B4Span17_71 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 19314633563504305872622788603475021378133425743579585232120970814931691524637985455799171764306365549975 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B4Span17_71_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 12 11532366582740556695653891549243465435611082615572819630315321190876844854348368204529319695884873096222004124655539109314793886190853201527053320969148328849548608512312629384428023809 (-25204490359620129/5000000000000000:ℚ) true)

private def tree_adv350B4Span17_71 : ChartTree 4 0 :=
  .leaf leaf_adv350B4Span17_71_0

private theorem support_adv350B4Span17_71 : ∀ j, ((model_adv350B4Span17_71.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_71_0_valid : leaf_adv350B4Span17_71_0.Valid model_adv350B4Span17_71 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_71) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B4Span17_71_0 (by decide +kernel)

private theorem valid_adv350B4Span17_71 : tree_adv350B4Span17_71.Valid model_adv350B4Span17_71 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B4Span17_71_0_valid

theorem middlePrimal_replay_adv350B4Span17_71 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_71.orders model_adv350B4Span17_71.signs := by
    simpa only [model_adv350B4Span17_71,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_71.orders model_adv350B4Span17_71.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_71.orders model_adv350B4Span17_71.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_71.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B4Span17_71.extra.eval (chartPoint p X)≤model_adv350B4Span17_71.extra.bound := by
    simp only [model_adv350B4Span17_71,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_71.signs i (model_adv350B4Span17_71.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_71 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_71,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_71 valid_adv350B4Span17_71
private def cap_adv350B4Span17_72_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3841571/100000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_72_1_valid : cap_adv350B4Span17_72_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_72_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_72_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1363061561117/2000000000000:ℚ),(35791419/100000000:ℚ),(35791419/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_72_5_valid : cap_adv350B4Span17_72_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_72_5) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_72 : ChartReplay 64 46 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 335943803957012598106374704950697272348191240441777510642553003108811742417344198109861868192508733504184230409077182153415147880973996102805301298111792939168189612453948598837222743888849115290746865671793745987965887806380294254796543047253461308626574484303783003773201985591055318212417401666655501983432818533125006776017630191949350932957967143888209003647507840975003443071746772046140883291560665442543461525779470768037975025864982978341384096061494704149410632184959075700989603359366903318697208975341859635746579974211499540621824517829430121944272993355347036344713434955854737738472215525705536907500760064372350351036167137228044571254926672988177168012689915218331055900542868561171873242142772200960325229068122293999440862861884154143626312494828958942354732554518871636053397959703567307428514742351995845706249258720257343096785810105386124543829817834661983140518819022939273528836576428790954530613606525248719593184048994647735830870703096256417189511672342024066835256667417611944315508159158441868126499871588961759089795734840153781762085544259961698170174851503778166614304747692762775190983516101077108642790804681813099887932739837075820717860767264154166113213 j.val
  caps := ![cap_adv350B4Span17_70_1,cap_adv350B4Span17_72_1,cap_adv350B4Span17_70_0,cap_adv350B4Span17_70_5,cap_adv350B4Span17_70_3,cap_adv350B4Span17_72_5]
  extra := asRow 0 0

private def leaf_adv350B4Span17_72_0 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 4405427553038691954182320620472570655783405524941564906144208745992347682762895638468883341305113449647686829149174255380753963461465863905828130052056272804648621614987814960177971322116748222053873401623266150943329927098989943054376931936076288 (-1268506714455488133/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_72_1 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 4151586506069919156710314218555647535245251913650993115635068776719646669530444195182009329837896714756803927992078565745909318561355455574225778408170201817268888826921666287872285526968521124951330289564353872064512596137185461597454386098999430 (-2390830523214677583/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_72_2 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 4273335046672078133346561607669673444429776329984946744386225002349099266063351055243569638887955106489726306410862759806402876127074491019304542268353848124793816566767535592394758986460691116668754803259166126015123087975608615356273906895979010 (-492188702949893307/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_72_3 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 4386510943078171341587390103569388479782349428830819366887526034046650546377010867292111972285758367916667039987902623525465516041829781474927695332443286178388096311502573844361669864133560553011100810144742346268229153406199814937597043615629827 (-631529911746830410257/125000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_72_4 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 4341060766920269525822451814385521477080660938885631239779786066937257023613989275676885257699117751480868536122918550814637939326684300423623428817326355951760632673412734160247438810137534602764145640360285939626750860760672257622694943187435778 (-2499945636894432267/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_72_5 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 4342095220799964201676389654236179554887058967549614905568949786212344458094522441251245431280640386067910436820564359767562314058512901640377531870452519694549326022360163949188238143700474539141813799936398693026058610629738892426194577361371392 (-250054135768836448821/50000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_72_6 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 1645684273746087335405744635207699959473825588216241932411247322870441942778001137287197310761914622085155759861240374126985218901453001056930244417023916782221745434066123445168494744335730423465601990785013688087089245744740473922225437269143682 (-600283627388745430173/125000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_72_7 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 3599267212796655590033163468236671441186868683017275229314359475832464576797152290797495155258138883171505512109189216949723669321275884919620285521823599036310047830206179174149773468401667229157101151610138336520935652848879010027540051334127744 (-306822460559969019/62500000000000000:ℚ) true)
private def leaf_adv350B4Span17_72_8 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 2815197952276887456638282982993650105417894401357488132674214221312338095176476696098914607116016419863943199196558357765783088475513840646046565139271517587987545010333178630877066852743853648114750065928424090116773970927817260213060593313734784 (-50340426845460838269/10000000000000000000:ℚ) true)

private def tree_adv350B4Span17_72 : ChartTree 46 6 :=
  .split 2 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv350B4Span17_72_0)
          (.leaf leaf_adv350B4Span17_72_1))
        (.leaf leaf_adv350B4Span17_72_2))
      (.leaf leaf_adv350B4Span17_72_3))
    (.split 0 false
      (.split 2 true
        (.leaf leaf_adv350B4Span17_72_4)
        (.split 0 true
          (.leaf leaf_adv350B4Span17_72_5)
          (.leaf leaf_adv350B4Span17_72_6)))
      (.split 2 true
        (.leaf leaf_adv350B4Span17_72_7)
        (.leaf leaf_adv350B4Span17_72_8)))

private theorem support_adv350B4Span17_72 : ∀ j, ((model_adv350B4Span17_72.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_72_0_valid : leaf_adv350B4Span17_72_0.Valid model_adv350B4Span17_72 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_72) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false) leaf_adv350B4Span17_72_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_72_1_valid : leaf_adv350B4Span17_72_1.Valid model_adv350B4Span17_72 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_72) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B4Span17_72_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_72_2_valid : leaf_adv350B4Span17_72_2.Valid model_adv350B4Span17_72 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_72) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B4Span17_72_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_72_3_valid : leaf_adv350B4Span17_72_3.Valid model_adv350B4Span17_72 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_72) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_72_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_72_4_valid : leaf_adv350B4Span17_72_4.Valid model_adv350B4Span17_72 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_72) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_adv350B4Span17_72_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_72_5_valid : leaf_adv350B4Span17_72_5.Valid model_adv350B4Span17_72 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_72) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_adv350B4Span17_72_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_72_6_valid : leaf_adv350B4Span17_72_6.Valid model_adv350B4Span17_72 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_72) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_adv350B4Span17_72_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_72_7_valid : leaf_adv350B4Span17_72_7.Valid model_adv350B4Span17_72 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_72) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_adv350B4Span17_72_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_72_8_valid : leaf_adv350B4Span17_72_8.Valid model_adv350B4Span17_72 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_72) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true) leaf_adv350B4Span17_72_8 (by decide +kernel)

private theorem valid_adv350B4Span17_72 : tree_adv350B4Span17_72.Valid model_adv350B4Span17_72 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B4Span17_72_0_valid,leaf_adv350B4Span17_72_1_valid⟩,leaf_adv350B4Span17_72_2_valid⟩,leaf_adv350B4Span17_72_3_valid⟩,⟨⟨leaf_adv350B4Span17_72_4_valid,⟨leaf_adv350B4Span17_72_5_valid,leaf_adv350B4Span17_72_6_valid⟩⟩,⟨leaf_adv350B4Span17_72_7_valid,leaf_adv350B4Span17_72_8_valid⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span17_72 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_72.orders model_adv350B4Span17_72.signs := by
    simpa only [model_adv350B4Span17_72,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_72.orders model_adv350B4Span17_72.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_72.orders model_adv350B4Span17_72.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_72.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_70_1_valid
    · exact cap_adv350B4Span17_72_1_valid
    · exact cap_adv350B4Span17_70_0_valid
    · exact cap_adv350B4Span17_70_5_valid
    · exact cap_adv350B4Span17_70_3_valid
    · exact cap_adv350B4Span17_72_5_valid
  have hExtra : model_adv350B4Span17_72.extra.eval (chartPoint p X)≤model_adv350B4Span17_72.extra.bound := by
    simp only [model_adv350B4Span17_72,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_72.signs i (model_adv350B4Span17_72.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_72 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_72,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_72 valid_adv350B4Span17_72
private def model_adv350B4Span17_73 : ChartReplay 64 31 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 18112614817832744897264188871580706570206943005241259763467399907565290938217801198076712269196359265184133874419315314067384742997433674132374900306897728939591709301832127306139609789552407781169057123164761964175266485806598480455061368601582688852577136219831383486879254559261051119732379942152402308245449961600994724665109166086483099590603474815719731629990300878115753701712148464132947836134004018755124167742620224749586113890944349030435740700332969138587954233071901252774036748194434590318336083372461603334145455146214106760105765594575513354823247196655489224282606841561475903141358570194850639647515484935548460787534844923310282759177663632914453211308000398847134119644597814295850564762630203604777744199688474050851125636867100505527947176320839574451595492418899724677474897816463 j.val
  caps := ![cap_adv350B4Span17_70_1,cap_adv350B4Span17_70_0,cap_adv350B4Span17_72_1,cap_adv350B4Span17_70_5,cap_adv350B4Span17_70_3,cap_adv350B4Span17_70_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_73_0 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 4416008233315515848521509660535675031516142700193805486184535527022098727414047256286966210299482428899328872501021621392971164726790176179613493365789070275438826025393475367203064605622511335811876196974172692375189768467889995343633208231911554 (-635776661584030041/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_73_1 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 4013337130251795740685152367919472979880184640884513030063091355986401978606261155843966604639494410313939937259903508763165913913852935431340818165085409838682239732752507233468011669823506250792039195892844042950583996081021636332376078581141634 (-2311215006505244217/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_73_2 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 4179418329467994892464711865327220167577377355385337331097182477008380160484893842425918599800631673902084196140767679564137885599190190783930340141384514205997526066085029613383724586371335911679282495322164747275990088067357861594168127243645185 (-481371683427214632057/100000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_73_3 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 4127818655140164292195516604283629222049698991943620066814984991332827906783407913441715286422659972286636945992865774764851389053663948383208394971338888651113584616142457214966204083890482205753785479679762293187375636228561736403966395664609408 (-148571437579163331/31250000000000000:ℚ) true)
private def leaf_adv350B4Span17_73_4 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 4370028523042690112970374095236226725052743784736931620752627736255437526798985679886550875343636805177139722244311515188875356206995818230902833449860500453132875077064893536779545580112676963084297992947233759550562462317709879989548751247016074 (-1258313853377306709/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_73_5 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 4326453595709379055813260256351425123142708921539911761998693091769337072163192472958851901407932888772930041975304597333058841826522405157319364760380226052708182117021608205966632440626416557666821269470655824140508722401849743082709855157883018 (-2491533646564611003/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_73 : ChartTree 31 6 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 1 false
          (.split 0 true
            (.leaf leaf_adv350B4Span17_73_0)
            (.leaf leaf_adv350B4Span17_73_1))
          (.leaf leaf_adv350B4Span17_73_2))
        (.leaf leaf_adv350B4Span17_73_3))
      (.leaf leaf_adv350B4Span17_73_4))
    (.leaf leaf_adv350B4Span17_73_5)

private theorem support_adv350B4Span17_73 : ∀ j, ((model_adv350B4Span17_73.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_73_0_valid : leaf_adv350B4Span17_73_0.Valid model_adv350B4Span17_73 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_73) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv350B4Span17_73_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_73_1_valid : leaf_adv350B4Span17_73_1.Valid model_adv350B4Span17_73 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_73) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B4Span17_73_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_73_2_valid : leaf_adv350B4Span17_73_2.Valid model_adv350B4Span17_73 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_73) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_adv350B4Span17_73_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_73_3_valid : leaf_adv350B4Span17_73_3.Valid model_adv350B4Span17_73 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_73) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B4Span17_73_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_73_4_valid : leaf_adv350B4Span17_73_4.Valid model_adv350B4Span17_73 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_73) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B4Span17_73_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_73_5_valid : leaf_adv350B4Span17_73_5.Valid model_adv350B4Span17_73 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_73) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B4Span17_73_5 (by decide +kernel)

private theorem valid_adv350B4Span17_73 : tree_adv350B4Span17_73.Valid model_adv350B4Span17_73 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B4Span17_73_0_valid,leaf_adv350B4Span17_73_1_valid⟩,leaf_adv350B4Span17_73_2_valid⟩,leaf_adv350B4Span17_73_3_valid⟩,leaf_adv350B4Span17_73_4_valid⟩,leaf_adv350B4Span17_73_5_valid⟩

theorem middlePrimal_replay_adv350B4Span17_73 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_73.orders model_adv350B4Span17_73.signs := by
    simpa only [model_adv350B4Span17_73,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_73.orders model_adv350B4Span17_73.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_73.orders model_adv350B4Span17_73.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_73.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_70_1_valid
    · exact cap_adv350B4Span17_70_0_valid
    · exact cap_adv350B4Span17_72_1_valid
    · exact cap_adv350B4Span17_70_5_valid
    · exact cap_adv350B4Span17_70_3_valid
    · exact cap_adv350B4Span17_70_4_valid
  have hExtra : model_adv350B4Span17_73.extra.eval (chartPoint p X)≤model_adv350B4Span17_73.extra.bound := by
    simp only [model_adv350B4Span17_73,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_73.signs i (model_adv350B4Span17_73.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_73 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_73,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_73 valid_adv350B4Span17_73

private def model_adv350B4Span17_74 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 44689552295984592949105596313542810508378740052948853464299659203363600124157837442024110952596281393130365243377325083504834153437861773565540808148612724 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B4Span17_74_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 14 260971976520504501523830741495300058588975355926715321440884668089087136092968999443122813443254399674200186524978556604213203383734870264160755887380028771479582492003916028316559353343490932136163928583292006170625 (-1274116376872974623/250000000000000000:ℚ) true)

private def tree_adv350B4Span17_74 : ChartTree 6 0 :=
  .leaf leaf_adv350B4Span17_74_0

private theorem support_adv350B4Span17_74 : ∀ j, ((model_adv350B4Span17_74.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_74_0_valid : leaf_adv350B4Span17_74_0.Valid model_adv350B4Span17_74 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_74) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B4Span17_74_0 (by decide +kernel)

private theorem valid_adv350B4Span17_74 : tree_adv350B4Span17_74.Valid model_adv350B4Span17_74 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B4Span17_74_0_valid

theorem middlePrimal_replay_adv350B4Span17_74 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_74.orders model_adv350B4Span17_74.signs := by
    simpa only [model_adv350B4Span17_74,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_74.orders model_adv350B4Span17_74.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_74.orders model_adv350B4Span17_74.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_74.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B4Span17_74.extra.eval (chartPoint p X)≤model_adv350B4Span17_74.extra.bound := by
    simp only [model_adv350B4Span17_74,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_74.signs i (model_adv350B4Span17_74.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_74 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_74,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_74 valid_adv350B4Span17_74
private def cap_adv350B4Span17_75_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_75_3_valid : cap_adv350B4Span17_75_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_75_3) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_75 : ChartReplay 64 30 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 225886121188170203626950315027565227524700386700817150599678391929549077198542148952704213012438259084882364862328250702132263430039212420877808847877558052096239658365101873667442966205302720471246216762142062108364291417328553224568559416220590727079728091957653649855484214593761213205447389392524052388393708296267474821602306010547423921677108064509900807037702803141904369132748998431480930070263218261774878031859214704756586523622856129180319446429001733006464705736141348317112013256349542773283811513798351094829590921667627890477025306957506224090738106404781862437945082632874909627973336725859679361138468125802262724504293838731403837691269767036008722308836445016548221851111372274095280143338660957303169313543161497570897690520369899294850069096211394817848931 j.val
  caps := ![cap_adv350B4Span17_70_1,cap_adv350B4Span17_70_2,cap_adv350B4Span17_70_3,cap_adv350B4Span17_75_3,cap_adv350B4Span17_70_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_75_0 : ReplayLeaf 30 5 := (decodeReplayLeaf 16 4418480373619574582521575018334911801159138243562500732217119608180159751447964832673136966265933582748058446320550976125285014238829033418929987642068974619218351937000586218744695282882094622642863442148730724011151640676257545180437923250995330 (-39758286651148269/7812500000000000:ℚ) true)
private def leaf_adv350B4Span17_75_1 : ReplayLeaf 30 5 := (decodeReplayLeaf 16 4264775347800907451651613841133731581330847420886735575270706469019518648647701544977841467195732241201525748750471795278456206958666788795899839250311336631834345136270250471145110756051029118546172235269491457426512300036371478294506276815786114 (-1964811302154999/400000000000000:ℚ) true)
private def leaf_adv350B4Span17_75_2 : ReplayLeaf 30 5 := (decodeReplayLeaf 16 4322791266922914648555024112155711438085041968343062755357603719210716226554065541233692767854712646982826592382652969386700093388509755727897676575466792319540881161656065295207794258361145424938104099185824843642635017003527561700501507169251458 (-2489424532963565217/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_75_3 : ReplayLeaf 30 5 := (decodeReplayLeaf 16 4164740310603755216733095775825528097614946147717364742640833194548123634101426165734282613849726672589559682143955810914942931224479955672895851431986876613891244425541511592891566109156264948487019131330359762103767415718002294747931739355975808 (-23984055813865623/5000000000000000:ℚ) true)
private def leaf_adv350B4Span17_75_4 : ReplayLeaf 30 5 := (decodeReplayLeaf 16 4372692525043282697726556821039913422956745255393303182671294100240738023228853477143468454507352229668439457974672758968083719854338211662743964002862942976274200978449079636239243905498498763535249199675495445160271851471256257571797335971635330 (-1259080915870921701/250000000000000000:ℚ) true)

private def tree_adv350B4Span17_75 : ChartTree 30 5 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B4Span17_75_0)
          (.leaf leaf_adv350B4Span17_75_1))
        (.leaf leaf_adv350B4Span17_75_2))
      (.leaf leaf_adv350B4Span17_75_3))
    (.leaf leaf_adv350B4Span17_75_4)

private theorem support_adv350B4Span17_75 : ∀ j, ((model_adv350B4Span17_75.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_75_0_valid : leaf_adv350B4Span17_75_0.Valid model_adv350B4Span17_75 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B4Span17_75_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_75_1_valid : leaf_adv350B4Span17_75_1.Valid model_adv350B4Span17_75 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_75_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_75_2_valid : leaf_adv350B4Span17_75_2.Valid model_adv350B4Span17_75 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_75) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350B4Span17_75_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_75_3_valid : leaf_adv350B4Span17_75_3.Valid model_adv350B4Span17_75 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_75) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B4Span17_75_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_75_4_valid : leaf_adv350B4Span17_75_4.Valid model_adv350B4Span17_75 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_75) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_75_4 (by decide +kernel)

private theorem valid_adv350B4Span17_75 : tree_adv350B4Span17_75.Valid model_adv350B4Span17_75 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B4Span17_75_0_valid,leaf_adv350B4Span17_75_1_valid⟩,leaf_adv350B4Span17_75_2_valid⟩,leaf_adv350B4Span17_75_3_valid⟩,leaf_adv350B4Span17_75_4_valid⟩

theorem middlePrimal_replay_adv350B4Span17_75 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_75.orders model_adv350B4Span17_75.signs := by
    simpa only [model_adv350B4Span17_75,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_75.orders model_adv350B4Span17_75.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_75.orders model_adv350B4Span17_75.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_75.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_70_1_valid
    · exact cap_adv350B4Span17_70_2_valid
    · exact cap_adv350B4Span17_70_3_valid
    · exact cap_adv350B4Span17_75_3_valid
    · exact cap_adv350B4Span17_70_4_valid
  have hExtra : model_adv350B4Span17_75.extra.eval (chartPoint p X)≤model_adv350B4Span17_75.extra.bound := by
    simp only [model_adv350B4Span17_75,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_75.signs i (model_adv350B4Span17_75.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_75 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_75,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_75 valid_adv350B4Span17_75
private def cap_adv350B4Span17_76_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127741/20000000:ℚ),(127741/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_76_1_valid : cap_adv350B4Span17_76_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_76_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_76_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(127741/20000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_76_2_valid : cap_adv350B4Span17_76_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_76_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_76_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9829564111137/10000000000000:ℚ),(7456141/100000000:ℚ),(635967/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_76_3_valid : cap_adv350B4Span17_76_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_76_3) (p:=(37/10:ℚ)) (caps:=![⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_76_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(127741/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_76_4_valid : cap_adv350B4Span17_76_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_76_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_76_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(307173878493/312500000000:ℚ),(7456141/100000000:ℚ),(4030653/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_76_5_valid : cap_adv350B4Span17_76_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_76_5) (p:=(37/10:ℚ)) (caps:=![⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_76_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(307173878493/312500000000:ℚ),(4030653/100000000:ℚ),(7456141/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_76_6_valid : cap_adv350B4Span17_76_6.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_76_6) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_76 : ChartReplay 64 92 14 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 301465986543011318557498776786393479928107460333560197281255620100864048337734969470089562231724803937077749412128499356708377511994620702347624434173275967043799492599686207225847830411103981259393806957033395357672119000952678793365231253558753458918716427641816491316363003816916135697271793448986496271275547187198871071415183512588894945460354226515576255431963525449859741123375848847342950578604560506494827844370404742491906924898292684594680747925644109955750105718632359693447422233525605765176218158687774288138291297886151565455088930133114625152916851731249982966563832566750574127931796017498219993182902463514276308851762475229736715386430586301461913475855004500467821553565962284687626316729247861294355881506025504937808610053146726447577777090385405841392987113043757625840401762894620220315998129585666637048081336156094700961276204682842168908974038173240661696298816614526878741060637662262024606064867278013626928353414830557558230079573392677815759047805998617728980435304909219917020516799460427640149395654111714253293365392802139437811595208914719683093685184906438841375610695407879351532598143184736274789881882839087896963915071785508527390297258743381680993929886067681596589255066034894798678412804743476762921033466759081660880083933389581961076263658532845496426650791367390978994055779066904111247853023371175997328525788340802718892344759617520975926254583467967194673039171264388183877027599266839063041107734160614383961188293412896711646341652509538046175099522144020840943668794253441598099675525658471995422620052907801677233444468132670262484902912580276319184829603257795060596565759940087493438922272303611688321133962166078124215014824231013426056563716102537949904170836356121948357063427276295055294181045838083441540734612494738729542898226578143308642157574973580537555298033040603667080477427397691438965233327228542566471048933194339788680471400618625204658061457956826521087787074689737631152776014342460115027110214180016026742299729212388880058981996023101388441268160396963237566935121485645421373103659147448048474103829900755475038561173797147830615048224276609926684800498753594339464689135018291143959633158695544541375919856825201040187912576003486680978102507103203674286094987794256030037740158148930335528502241081161745568625877128646988305375771947454445632819302044742681156139734497386371157658003553306940115398691 j.val
  caps := ![cap_adv350B4Span17_70_1,cap_adv350B4Span17_76_1,cap_adv350B4Span17_76_2,cap_adv350B4Span17_76_3,cap_adv350B4Span17_76_4,cap_adv350B4Span17_76_5,cap_adv350B4Span17_76_6,cap_adv350B4Span17_70_3,cap_adv350B4Span17_70_4,cap_adv350B4Span17_70_2,cap_adv350B4Span17_72_1,cap_adv350B4Span17_70_0,cap_adv350B4Span17_72_5,cap_adv350B4Span17_70_5]
  extra := asRow 0 0

private def leaf_adv350B4Span17_76_0 : ReplayLeaf 92 14 := (decodeReplayLeaf 16 4420916725439919455671256095280173935079563829869818400757399136754706077385834464516803609809476343586154089688611082620743759892372411219256136803121550443649217725565284341602090116870048630815219218731129346851288668761159470328673839635746944 (-636483340353472509/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_76_1 : ReplayLeaf 92 14 := (decodeReplayLeaf 16 4402084768006377611166128392102092035999516026641499615934041971660608133651779404490881145669991079854584760097619050248272479300648873786097438056649742332665221978481997183534162758817105420004615751464577630392881454185147091357912498267848832 (-1267544180674208043/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_76_2 : ReplayLeaf 92 14 := (decodeReplayLeaf 16 4386015191833245564953738278420260498268244903366566559898035053845395901424306630930936993387280156011483174206335298031857832814790539923224089210600241613982742408822378801295776005910777954658580467078997673889248251386043965080044853352403072 (-1262917067810687619/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_76_3 : ReplayLeaf 92 14 := (decodeReplayLeaf 16 4393892565290026227223936694725606317340532028095166054598765541959541285203619293667473305907232544619246812967664086364628064541415886132602122144545072308997369863282239076768996521819991233393148256464826362766552963140293598276460307952746624 (-50607412855894839/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_76_4 : ReplayLeaf 92 14 := (decodeReplayLeaf 16 4048156980681667495647920871576727864592029918716502765968920266789640134651241804261503931985085205152321349438013371633581437417704165906612181338958757445687746842455804644059272122407657118312339471377905715751895475862120757613695255260962944 (-2331267181086900033/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_76_5 : ReplayLeaf 92 14 := (decodeReplayLeaf 16 3607087439285991843241977030879613925886647119620923565041109263493849085504678789203828018758788809803890355900387782173094368950797205131381005844141900124612184786128062885782158586659571061077400600720989177319177130922162116809726886064140418 (-1038631241278545393/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_76_6 : ReplayLeaf 92 14 := (decodeReplayLeaf 16 4227304675117722244691824211752958328017077557076548930440999485745466625437875925516012583375493939309693219301630288724862779750610092155951613486666585833764358550135984878473010073651716940317971212228144062545676440043033953768098423678263426 (-1217217686301237867/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_76_7 : ReplayLeaf 92 14 := (decodeReplayLeaf 16 4339313747138855015680206864746977532358640503567163380093639227839287377342637409841225368992038588065597237995134421383180764119130664090816803986116430998585417364302490774555622945211090789828880456745275981709467283819600473580588286630944898 (-49978792161643857/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_76_8 : ReplayLeaf 92 14 := (decodeReplayLeaf 16 4366979625537118799086374444384767064518199186798822957969499636420280210456648330610278927085074457265885449928722411658277944726594465225118777073567626977495409341676615814011202689542475854467727878032309323088442831705645905599893268791206018 (-2514871898682344967/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_76_9 : ReplayLeaf 92 14 := (decodeReplayLeaf 16 4134173272894698750321540852166212304749295515205639365182055179101802121205470900490555655429328562450102101620238094211751476312413016352306166439231931705367898829579006342082748594190097672783616967597808063133916784154821081253346031398060162 (-490719080883093483/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_76_10 : ReplayLeaf 92 14 := (decodeReplayLeaf 16 3543195983618294957000595960684738703173835516932693221347898974670129182968611462676163719179030436062961296366896896243123714149249407424501779385179839261860534361302512570348191264178012285425962814013361265950148360902513707546194472430465289 (-244140777315131199627/50000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_76_11 : ReplayLeaf 92 14 := (decodeReplayLeaf 16 4419092502553898888343621601741482291866193562434636328595082192056607814067973478526391808358109778850469519058858279064205226115053759846030560650107111359196201285055833409376498322161685698308653453540985819966331766502743908772131041817448578 (-508976575770194643/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_76_12 : ReplayLeaf 92 14 := (decodeReplayLeaf 16 3797416534377251163640588077468582408010328981783102779372291123751614190301977487916211221555991526545987011207559775178880989818375432024863008346365176443594707963949606032991703455556819510228337590743727171068535099886583204148919352256791052 (-2548559950011900549/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_76_13 : ReplayLeaf 92 14 := (decodeReplayLeaf 16 3881020255618287190192686165390105652310246840824860102833224988357166779310158128756582167322421138657620818021713735760930406322193229756722580757265315613343934716770986924379798784960022437285688780445028088949042718314916870112536377168552066 (-509252766440519577/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_76_14 : ReplayLeaf 92 14 := (decodeReplayLeaf 16 2474706578691468810518834657699248703105728886301332370960925685728084999852482214679040157254395303649224244105375681378750583665993594892697280989777997969358691685501512587313294270159807744566517748618343313167338066608364783969554033728454786 (-252449292448212871917/50000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_76_15 : ReplayLeaf 92 14 := (decodeReplayLeaf 16 2215185164833823105616723768720833092410621067754950379805832192512475392690161518986555596960796503083737970681885373020742865847368547338964832479785918970674674235500751277270207958501074271895090927284797832087322587701043719542888044542722572 (-1244485068687261669621/250000000000000000000:ℚ) true)

private def tree_adv350B4Span17_76 : ChartTree 92 14 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_adv350B4Span17_76_0)
                    (.leaf leaf_adv350B4Span17_76_1))
                  (.leaf leaf_adv350B4Span17_76_2))
                (.leaf leaf_adv350B4Span17_76_3))
              (.leaf leaf_adv350B4Span17_76_4))
            (.leaf leaf_adv350B4Span17_76_5))
          (.leaf leaf_adv350B4Span17_76_6))
        (.leaf leaf_adv350B4Span17_76_7))
      (.split 2 true
        (.leaf leaf_adv350B4Span17_76_8)
        (.split 1 true
          (.leaf leaf_adv350B4Span17_76_9)
          (.leaf leaf_adv350B4Span17_76_10))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv350B4Span17_76_11)
        (.leaf leaf_adv350B4Span17_76_12))
      (.split 2 true
        (.leaf leaf_adv350B4Span17_76_13)
        (.split 1 true
          (.leaf leaf_adv350B4Span17_76_14)
          (.leaf leaf_adv350B4Span17_76_15))))

private theorem support_adv350B4Span17_76 : ∀ j, ((model_adv350B4Span17_76.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_76_0_valid : leaf_adv350B4Span17_76_0.Valid model_adv350B4Span17_76 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_76) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B4Span17_76_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_76_1_valid : leaf_adv350B4Span17_76_1.Valid model_adv350B4Span17_76 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_76) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_76_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_76_2_valid : leaf_adv350B4Span17_76_2.Valid model_adv350B4Span17_76 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_76) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv350B4Span17_76_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_76_3_valid : leaf_adv350B4Span17_76_3.Valid model_adv350B4Span17_76 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_76) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv350B4Span17_76_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_76_4_valid : leaf_adv350B4Span17_76_4.Valid model_adv350B4Span17_76 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_76) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B4Span17_76_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_76_5_valid : leaf_adv350B4Span17_76_5.Valid model_adv350B4Span17_76 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_76) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_adv350B4Span17_76_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_76_6_valid : leaf_adv350B4Span17_76_6.Valid model_adv350B4Span17_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B4Span17_76_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_76_7_valid : leaf_adv350B4Span17_76_7.Valid model_adv350B4Span17_76 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_76) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B4Span17_76_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_76_8_valid : leaf_adv350B4Span17_76_8.Valid model_adv350B4Span17_76 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_76) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv350B4Span17_76_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_76_9_valid : leaf_adv350B4Span17_76_9.Valid model_adv350B4Span17_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B4Span17_76_9 (by decide +kernel)
private theorem leaf_adv350B4Span17_76_10_valid : leaf_adv350B4Span17_76_10.Valid model_adv350B4Span17_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B4Span17_76_10 (by decide +kernel)
private theorem leaf_adv350B4Span17_76_11_valid : leaf_adv350B4Span17_76_11.Valid model_adv350B4Span17_76 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_76) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv350B4Span17_76_11 (by decide +kernel)
private theorem leaf_adv350B4Span17_76_12_valid : leaf_adv350B4Span17_76_12.Valid model_adv350B4Span17_76 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_76) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true) leaf_adv350B4Span17_76_12 (by decide +kernel)
private theorem leaf_adv350B4Span17_76_13_valid : leaf_adv350B4Span17_76_13.Valid model_adv350B4Span17_76 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_76) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv350B4Span17_76_13 (by decide +kernel)
private theorem leaf_adv350B4Span17_76_14_valid : leaf_adv350B4Span17_76_14.Valid model_adv350B4Span17_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B4Span17_76_14 (by decide +kernel)
private theorem leaf_adv350B4Span17_76_15_valid : leaf_adv350B4Span17_76_15.Valid model_adv350B4Span17_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B4Span17_76_15 (by decide +kernel)

private theorem valid_adv350B4Span17_76 : tree_adv350B4Span17_76.Valid model_adv350B4Span17_76 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B4Span17_76_0_valid,leaf_adv350B4Span17_76_1_valid⟩,leaf_adv350B4Span17_76_2_valid⟩,leaf_adv350B4Span17_76_3_valid⟩,leaf_adv350B4Span17_76_4_valid⟩,leaf_adv350B4Span17_76_5_valid⟩,leaf_adv350B4Span17_76_6_valid⟩,leaf_adv350B4Span17_76_7_valid⟩,⟨leaf_adv350B4Span17_76_8_valid,⟨leaf_adv350B4Span17_76_9_valid,leaf_adv350B4Span17_76_10_valid⟩⟩⟩,⟨⟨leaf_adv350B4Span17_76_11_valid,leaf_adv350B4Span17_76_12_valid⟩,⟨leaf_adv350B4Span17_76_13_valid,⟨leaf_adv350B4Span17_76_14_valid,leaf_adv350B4Span17_76_15_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span17_76 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_76.orders model_adv350B4Span17_76.signs := by
    simpa only [model_adv350B4Span17_76,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_76.orders model_adv350B4Span17_76.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_76.orders model_adv350B4Span17_76.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_76.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_70_1_valid
    · exact cap_adv350B4Span17_76_1_valid
    · exact cap_adv350B4Span17_76_2_valid
    · exact cap_adv350B4Span17_76_3_valid
    · exact cap_adv350B4Span17_76_4_valid
    · exact cap_adv350B4Span17_76_5_valid
    · exact cap_adv350B4Span17_76_6_valid
    · exact cap_adv350B4Span17_70_3_valid
    · exact cap_adv350B4Span17_70_4_valid
    · exact cap_adv350B4Span17_70_2_valid
    · exact cap_adv350B4Span17_72_1_valid
    · exact cap_adv350B4Span17_70_0_valid
    · exact cap_adv350B4Span17_72_5_valid
    · exact cap_adv350B4Span17_70_5_valid
  have hExtra : model_adv350B4Span17_76.extra.eval (chartPoint p X)≤model_adv350B4Span17_76.extra.bound := by
    simp only [model_adv350B4Span17_76,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_76.signs i (model_adv350B4Span17_76.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_76 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_76,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_76 valid_adv350B4Span17_76
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (37/10 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 7) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 7 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 7 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span17_70 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_71 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_72 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_73 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_74 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_75 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_76 p ha hb X h

#print axioms solution
