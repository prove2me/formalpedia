-- Prove2me | solution 1 for Hlawka350.advB4Span17p22
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:35:16.218576+00:00
-- url     : https://prove2.me/submissions/39546d99-4e53-41e7-83e4-691eaf376713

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
private def cap_adv350B4Span17_77_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_77_0_valid : cap_adv350B4Span17_77_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_77_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_77_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_77_1_valid : cap_adv350B4Span17_77_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_77_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_77_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_77_2_valid : cap_adv350B4Span17_77_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_77_2) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_77_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3963299/20000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_77_3_valid : cap_adv350B4Span17_77_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_77_3) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_77 : ChartReplay 64 19 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 186416185211941315522907555642793188841581101595739931117185352907079269633281470681588905566603648580247594779221624426584368223332299532347069064648485153729478042721795353415261857070579014966678442505617092544232052689467156209604771657167379913493232648541719406483015830856527818502099848083646425396047206799282771492540362554839736160504692055431937842600217424702288385372545950576426610606212354219129432842409928240524435733724525643233561731809584524935566046395814267204365356439 j.val
  caps := ![cap_adv350B4Span17_77_0,cap_adv350B4Span17_77_1,cap_adv350B4Span17_77_2,cap_adv350B4Span17_77_3]
  extra := asRow 0 0

private def leaf_adv350B4Span17_77_0 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 4410690283429843043311242705183504015022219055982887162643926603353985302081647015379154497797459969542602998750691783336318488358681911528096505590923347380829905043516582646200210866753377087509362490782570638305745449510607605586159593106604544 (-2540044112083215699/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_77_1 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 4227231431146685600696579767531573297820516996397225368360057298195713675970317401232711983529079465160084318372790444104704548767224791907398666462832022707088132071361676905582691389435994990408662664340118648834953761536287467896792206070460544 (-48687864434561679/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_77_2 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 4189220727435230731014811312825161413672665550040976149029187797361353336475093382589071498577074930420337825330871476591101887080243925212982180541528137317828284523162133022052516574630675180458899953316284574133286007021856413451236995170209920 (-2412503488641814917/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_77 : ChartTree 19 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B4Span17_77_0)
      (.leaf leaf_adv350B4Span17_77_1))
    (.leaf leaf_adv350B4Span17_77_2)

private theorem support_adv350B4Span17_77 : ∀ j, ((model_adv350B4Span17_77.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_77_0_valid : leaf_adv350B4Span17_77_0.Valid model_adv350B4Span17_77 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_77) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B4Span17_77_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_77_1_valid : leaf_adv350B4Span17_77_1.Valid model_adv350B4Span17_77 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_77) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B4Span17_77_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_77_2_valid : leaf_adv350B4Span17_77_2.Valid model_adv350B4Span17_77 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_77) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_77_2 (by decide +kernel)

private theorem valid_adv350B4Span17_77 : tree_adv350B4Span17_77.Valid model_adv350B4Span17_77 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B4Span17_77_0_valid,leaf_adv350B4Span17_77_1_valid⟩,leaf_adv350B4Span17_77_2_valid⟩

theorem middlePrimal_replay_adv350B4Span17_77 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_77.orders model_adv350B4Span17_77.signs := by
    simpa only [model_adv350B4Span17_77,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_77.orders model_adv350B4Span17_77.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_77.orders model_adv350B4Span17_77.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_77.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_77_0_valid
    · exact cap_adv350B4Span17_77_1_valid
    · exact cap_adv350B4Span17_77_2_valid
    · exact cap_adv350B4Span17_77_3_valid
  have hExtra : model_adv350B4Span17_77.extra.eval (chartPoint p X)≤model_adv350B4Span17_77.extra.bound := by
    simp only [model_adv350B4Span17_77,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_77.signs i (model_adv350B4Span17_77.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_77 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_77,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_77 valid_adv350B4Span17_77
private def cap_adv350B4Span17_78_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(4047423/100000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_78_0_valid : cap_adv350B4Span17_78_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_78_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_78_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3963299/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_78_2_valid : cap_adv350B4Span17_78_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_78_2) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_78 : ChartReplay 64 24 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 1005897940225728898331355669398493023277778056165616738185907040838196128882115262593086998489917914254028465186256683835324482397527897861244699238726489696663189717788962576621816378083292804301511829205506838606036829080555028770473965191120030340308513579964889724512483123188816522512336902069006314299361759048407360706537059069903012948111250435724641905779823384446752918108096813527475204186460839704116274041609211921868329158946944325907782656390030213246789393856086695072474134817254766555243282035363812388554792823572027040836678142628221508599292276279042087208590875073027969114674395030069768866388651662 j.val
  caps := ![cap_adv350B4Span17_78_0,cap_adv350B4Span17_77_0,cap_adv350B4Span17_78_2,cap_adv350B4Span17_77_1,cap_adv350B4Span17_77_2,cap_adv350B4Span17_77_3]
  extra := asRow 0 0

private def leaf_adv350B4Span17_78_0 : ReplayLeaf 24 6 := (decodeReplayLeaf 16 4425320219658757530208943347338243820119727429763845943964992073402841030409341510910864667237511733413105043060562351279958642681244076837782921130870271360299370350903789338656546641084819094527330289931507534120480908008281403320242944612663552 (-509693860119134547/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_78_1 : ReplayLeaf 24 6 := (decodeReplayLeaf 16 4183720396936045729763183966994986288973666249934642057454363973336415402429013856435436960187632411234640298145363084118981713066568343863874154947350009540884311247097922517206655737537390227874911838430692880265425914401146766343634484916572288 (-2409335908823299233/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_78_2 : ReplayLeaf 24 6 := (decodeReplayLeaf 16 4326061745673722464012133355803093312051141851134712231034539939658329056074717628770199929303405623198690931783183382966054574778461946009821934214554248340146355808435925914718596691575043749646589236311316277338293354411964412724628253963948164 (-622826989522307433/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_78_3 : ReplayLeaf 24 6 := (decodeReplayLeaf 16 4336746848098441361742915544708168171877637794633257073870619735446155791600337845672026532213935607512875861643797185351403313503318209861632779306569027419906191444022646756849174516327093806383260921615355033076880903197606402445866403954167946 (-499492272597259443/100000000000000000:ℚ) true)

private def tree_adv350B4Span17_78 : ChartTree 24 6 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.leaf leaf_adv350B4Span17_78_0)
        (.leaf leaf_adv350B4Span17_78_1))
      (.leaf leaf_adv350B4Span17_78_2))
    (.leaf leaf_adv350B4Span17_78_3)

private theorem support_adv350B4Span17_78 : ∀ j, ((model_adv350B4Span17_78.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_78_0_valid : leaf_adv350B4Span17_78_0.Valid model_adv350B4Span17_78 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_78) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv350B4Span17_78_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_78_1_valid : leaf_adv350B4Span17_78_1.Valid model_adv350B4Span17_78 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_78) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B4Span17_78_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_78_2_valid : leaf_adv350B4Span17_78_2.Valid model_adv350B4Span17_78 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_78) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B4Span17_78_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_78_3_valid : leaf_adv350B4Span17_78_3.Valid model_adv350B4Span17_78 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_78) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B4Span17_78_3 (by decide +kernel)

private theorem valid_adv350B4Span17_78 : tree_adv350B4Span17_78.Valid model_adv350B4Span17_78 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B4Span17_78_0_valid,leaf_adv350B4Span17_78_1_valid⟩,leaf_adv350B4Span17_78_2_valid⟩,leaf_adv350B4Span17_78_3_valid⟩

theorem middlePrimal_replay_adv350B4Span17_78 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_78.orders model_adv350B4Span17_78.signs := by
    simpa only [model_adv350B4Span17_78,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_78.orders model_adv350B4Span17_78.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_78.orders model_adv350B4Span17_78.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_78.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_78_0_valid
    · exact cap_adv350B4Span17_77_0_valid
    · exact cap_adv350B4Span17_78_2_valid
    · exact cap_adv350B4Span17_77_1_valid
    · exact cap_adv350B4Span17_77_2_valid
    · exact cap_adv350B4Span17_77_3_valid
  have hExtra : model_adv350B4Span17_78.extra.eval (chartPoint p X)≤model_adv350B4Span17_78.extra.bound := by
    simp only [model_adv350B4Span17_78,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_78.signs i (model_adv350B4Span17_78.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_78 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_78,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_78 valid_adv350B4Span17_78

private def model_adv350B4Span17_79 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 808902130807536158513229232601047582391665580867426469875203028692660084711221392385127760626708529800376171584310618037133802092 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B4Span17_79_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 15 977715935218653351827711555559178468812292086917486051436798886838299081040917190550218038944648790635369339232331006472223407535611630792898284055271524632812168927224923001516786854730873697823663749327667658680015145900925591586 (-9905290138817293713/1953125000000000000:ℚ) true)

private def tree_adv350B4Span17_79 : ChartTree 5 0 :=
  .leaf leaf_adv350B4Span17_79_0

private theorem support_adv350B4Span17_79 : ∀ j, ((model_adv350B4Span17_79.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_79_0_valid : leaf_adv350B4Span17_79_0.Valid model_adv350B4Span17_79 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_79) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B4Span17_79_0 (by decide +kernel)

private theorem valid_adv350B4Span17_79 : tree_adv350B4Span17_79.Valid model_adv350B4Span17_79 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B4Span17_79_0_valid

theorem middlePrimal_replay_adv350B4Span17_79 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_79.orders model_adv350B4Span17_79.signs := by
    simpa only [model_adv350B4Span17_79,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_79.orders model_adv350B4Span17_79.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_79.orders model_adv350B4Span17_79.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_79.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B4Span17_79.extra.eval (chartPoint p X)≤model_adv350B4Span17_79.extra.bound := by
    simp only [model_adv350B4Span17_79,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_79.signs i (model_adv350B4Span17_79.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_79 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_79,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_79 valid_adv350B4Span17_79

private def model_adv350B4Span17_80 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 45678936233631719929746034788024886155586885923774039890999670039848449579972558925124628384949078454270222005133608236990725507364432606350561850258651756 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B4Span17_80_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 4422330865438317354694329500802012885159377493147949900914378201639506037379869555063592608017881105738384956928502935421431281731005864702519573943542357355288582356755334183844187577324434521233086345967290549467654434561612479491287172646080546 (-2546747792489116299/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_80 : ChartTree 6 0 :=
  .leaf leaf_adv350B4Span17_80_0

private theorem support_adv350B4Span17_80 : ∀ j, ((model_adv350B4Span17_80.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_80_0_valid : leaf_adv350B4Span17_80_0.Valid model_adv350B4Span17_80 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_80) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B4Span17_80_0 (by decide +kernel)

private theorem valid_adv350B4Span17_80 : tree_adv350B4Span17_80.Valid model_adv350B4Span17_80 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B4Span17_80_0_valid

theorem middlePrimal_replay_adv350B4Span17_80 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_80.orders model_adv350B4Span17_80.signs := by
    simpa only [model_adv350B4Span17_80,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_80.orders model_adv350B4Span17_80.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_80.orders model_adv350B4Span17_80.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_80.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B4Span17_80.extra.eval (chartPoint p X)≤model_adv350B4Span17_80.extra.bound := by
    simp only [model_adv350B4Span17_80,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_80.signs i (model_adv350B4Span17_80.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_80 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_80,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_80 valid_adv350B4Span17_80
private def cap_adv350B4Span17_81_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_81_3_valid : cap_adv350B4Span17_81_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_81_3) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_81 : ChartReplay 64 21 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 942358566564895160910985427621073285177625772316002284217885014548086930110968899220324457161678711112043725168105585864617711811874811862661252841341066274411324010440725666431805570295036817763104566892645361009344091154893533451781158872384181657711738154777881415630297896734673394058572096214542449677032283223148499531716559996753254089628592879851130223642598471113223984449627530945066952805933746071219190220183321238000822817823347151370437561555383980602550258905658510377304070825512444350530399591898927442804088658713130219507093 j.val
  caps := ![cap_adv350B4Span17_77_1,cap_adv350B4Span17_77_0,cap_adv350B4Span17_77_2,cap_adv350B4Span17_81_3,cap_adv350B4Span17_77_3]
  extra := asRow 0 0

private def leaf_adv350B4Span17_81_0 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 4413455191242595313337002579362564946838125153950822340723043731218422720711391109812906905400523808569150249822093364293767659397107678229664320073103576630176183598670812352717041536954003570123858420706155602472796551230733197378977130753392770 (-2541636408506947953/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_81_1 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 4256549518496146726722767001906528439492455069798419107376782732510867525779627569394202982592814757018066031612809203049166343755888232500643653891617552837365325073881256602433910384524664036837176592194230058011805368388378519425168396739502210 (-49025540483895111/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_81_2 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 4308372623401340952387232789031724786178386526832405449708641779126845130375724128706983740489692470357264947644478504517050447355170750118295396297516869295937171969863177026281490280495463443877285165064429082876601645558315073562162943477137538 (-2481121070079492867/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_81_3 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 4072955196122890020848991655077246770007100002059578446197954416280879096464884445449839236761796338016063094528116742796222643578910439509768737414932132285597256102492047245490946975855124233572200762920408931745492728660863621178698107179061378 (-9382192262175471/2000000000000000:ℚ) true)
private def leaf_adv350B4Span17_81_4 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 4178298884451213383455668998147788065482997773241657132454802430899750599369086696033554927904525229793674012993062795771685624162688822338001007789305882395596300541631182466789426806349125954200387995382557038613865948191307731184179055757992066 (-2406213775563845733/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_81 : ChartTree 21 5 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B4Span17_81_0)
          (.leaf leaf_adv350B4Span17_81_1))
        (.leaf leaf_adv350B4Span17_81_2))
      (.leaf leaf_adv350B4Span17_81_3))
    (.leaf leaf_adv350B4Span17_81_4)

private theorem support_adv350B4Span17_81 : ∀ j, ((model_adv350B4Span17_81.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_81_0_valid : leaf_adv350B4Span17_81_0.Valid model_adv350B4Span17_81 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_81) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B4Span17_81_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_81_1_valid : leaf_adv350B4Span17_81_1.Valid model_adv350B4Span17_81 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_81) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_81_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_81_2_valid : leaf_adv350B4Span17_81_2.Valid model_adv350B4Span17_81 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_81) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350B4Span17_81_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_81_3_valid : leaf_adv350B4Span17_81_3.Valid model_adv350B4Span17_81 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_81) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B4Span17_81_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_81_4_valid : leaf_adv350B4Span17_81_4.Valid model_adv350B4Span17_81 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_81) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_81_4 (by decide +kernel)

private theorem valid_adv350B4Span17_81 : tree_adv350B4Span17_81.Valid model_adv350B4Span17_81 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B4Span17_81_0_valid,leaf_adv350B4Span17_81_1_valid⟩,leaf_adv350B4Span17_81_2_valid⟩,leaf_adv350B4Span17_81_3_valid⟩,leaf_adv350B4Span17_81_4_valid⟩

theorem middlePrimal_replay_adv350B4Span17_81 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_81.orders model_adv350B4Span17_81.signs := by
    simpa only [model_adv350B4Span17_81,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_81.orders model_adv350B4Span17_81.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_81.orders model_adv350B4Span17_81.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_81.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_77_1_valid
    · exact cap_adv350B4Span17_77_0_valid
    · exact cap_adv350B4Span17_77_2_valid
    · exact cap_adv350B4Span17_81_3_valid
    · exact cap_adv350B4Span17_77_3_valid
  have hExtra : model_adv350B4Span17_81.extra.eval (chartPoint p X)≤model_adv350B4Span17_81.extra.bound := by
    simp only [model_adv350B4Span17_81,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_81.signs i (model_adv350B4Span17_81.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_81 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_81,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_81 valid_adv350B4Span17_81
private def cap_adv350B4Span17_82_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3841571/100000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_82_4_valid : cap_adv350B4Span17_82_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_82_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_82 : ChartReplay 64 45 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 1492908205680332483229135693331634805102737210083049659959079681508890773652659746274494185717388363277233078382245147453300721948364370819647372039504056672103894891395329593084928932900644698037454969977744110237074867850254906024885788304531772238389445604528588447732030004894115377311690191224206209555675653776551864642187262363654033971133689118609347844361044955838368671642468775041246442072953662798400569330822460082186284879230214487257572268366832521811886072802599279283981411497885381610759389371656064843158382442689076336169208818750382815858488715092626351713800103321129467737002408471846371411700849740266520096202171163313302055687040283161476599015109793981534247170254895388638785559383082620149915888553311388280464639760817986516085429639169030851251192537394356216246601743733986338619658505493197205675899598304572097943823156947302040661035344187771886612843269763138992934805060609957574655603804247498349379906949006354715443594147183021487828986379776649107740709033434952651376592924508261515770784049389167063002231912017782726549473549771403438606021846685793118333569948757315205563713513448917336925692597559439155237140669286962 j.val
  caps := ![cap_adv350B4Span17_77_0,cap_adv350B4Span17_77_2,cap_adv350B4Span17_77_3,cap_adv350B4Span17_77_1,cap_adv350B4Span17_82_4,cap_adv350B4Span17_78_0,cap_adv350B4Span17_78_2]
  extra := asRow 0 0

private def leaf_adv350B4Span17_82_0 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 4425407607113532674525185376609944204089435762354648644474811893711525931632619073419794443905375594383887109629896921159254318269270695662724986309994933396446865652478039712980523801488589857537021496502219569162026780657941658692030778585546880 (-1274259808715283/250000000000000:ℚ) true)
private def leaf_adv350B4Span17_82_1 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 4029911157344934683076841442425082564059712885338396312779484977491568985285498033864432606694180421677888829917927849331037896252980138431749738737684633497330394638934991289761443561748922866219119085791028591755204040682180736197653553980256384 (-46415193656778273/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_82_2 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 3587801561979318923277560401530396875386180453432724647408137064714274922096237732551875086933623722403249692074881638602887394656488299214974411614769531772003185661550311237515662133838887228789078563942970734824852950035237433018493174474952834 (-129134753924815821/31250000000000000:ℚ) true)
private def leaf_adv350B4Span17_82_3 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 4182967901088522954417432609480326446346974699115173252849225743779804213365353615408562770810444879796400463644800156408865500991725911994575714078244665439232662943981040174943666336597574244570395378386891440523685298577408013175788674729848962 (-2408902564471767903/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_82_4 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 4391152193686631821935326773522311810197654667604377263281337398372151716980359802005981017593153051071519768267319771344552035317645144888210152793354590331792601758242905996135673532062449216786139506624961266542505718704982676397918775239475330 (-2528792523641471883/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_82_5 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 4323010529991257841118701702360391583934631183530848814608597951757590265921147195189432763427061221490058967998503653889912195296933537020649421869191028327572194178072666207747590627872531156528066687545825753915726156114220816914625286881321090 (-1244775401090338557/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_82_6 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 3774858823879338782410920422978073211326442402778013512002258272329251623031535734451907620185937534997430606621331105651221667956132816641892793387624805347729585294307042159469750040464186576107556017268364314865416785031203600105925433269809282 (-2491102857217536129213/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_82_7 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 4300579824330746827217088939158758179765186106533949200654063595607092129388157921990309560218906183726021940674894211683162855079760721968044861678470784204623690295977881541123639046342713297990818391879832498205235120831172971754310715028738176 (-309579171188964686271/62500000000000000000:ℚ) true)

private def tree_adv350B4Span17_82 : ChartTree 45 7 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv350B4Span17_82_0)
              (.leaf leaf_adv350B4Span17_82_1))
            (.leaf leaf_adv350B4Span17_82_2))
          (.leaf leaf_adv350B4Span17_82_3))
        (.leaf leaf_adv350B4Span17_82_4))
      (.split 1 false
        (.leaf leaf_adv350B4Span17_82_5)
        (.leaf leaf_adv350B4Span17_82_6)))
    (.leaf leaf_adv350B4Span17_82_7)

private theorem support_adv350B4Span17_82 : ∀ j, ((model_adv350B4Span17_82.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_82_0_valid : leaf_adv350B4Span17_82_0.Valid model_adv350B4Span17_82 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_82) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_adv350B4Span17_82_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_82_1_valid : leaf_adv350B4Span17_82_1.Valid model_adv350B4Span17_82 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_82) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B4Span17_82_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_82_2_valid : leaf_adv350B4Span17_82_2.Valid model_adv350B4Span17_82 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_82) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv350B4Span17_82_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_82_3_valid : leaf_adv350B4Span17_82_3.Valid model_adv350B4Span17_82 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_82) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B4Span17_82_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_82_4_valid : leaf_adv350B4Span17_82_4.Valid model_adv350B4Span17_82 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_82) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_82_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_82_5_valid : leaf_adv350B4Span17_82_5.Valid model_adv350B4Span17_82 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_82) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false) leaf_adv350B4Span17_82_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_82_6_valid : leaf_adv350B4Span17_82_6.Valid model_adv350B4Span17_82 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_82) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true) leaf_adv350B4Span17_82_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_82_7_valid : leaf_adv350B4Span17_82_7.Valid model_adv350B4Span17_82 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_82) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_82_7 (by decide +kernel)

private theorem valid_adv350B4Span17_82 : tree_adv350B4Span17_82.Valid model_adv350B4Span17_82 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B4Span17_82_0_valid,leaf_adv350B4Span17_82_1_valid⟩,leaf_adv350B4Span17_82_2_valid⟩,leaf_adv350B4Span17_82_3_valid⟩,leaf_adv350B4Span17_82_4_valid⟩,⟨leaf_adv350B4Span17_82_5_valid,leaf_adv350B4Span17_82_6_valid⟩⟩,leaf_adv350B4Span17_82_7_valid⟩

theorem middlePrimal_replay_adv350B4Span17_82 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_82.orders model_adv350B4Span17_82.signs := by
    simpa only [model_adv350B4Span17_82,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_82.orders model_adv350B4Span17_82.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_82.orders model_adv350B4Span17_82.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_82.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_77_0_valid
    · exact cap_adv350B4Span17_77_2_valid
    · exact cap_adv350B4Span17_77_3_valid
    · exact cap_adv350B4Span17_77_1_valid
    · exact cap_adv350B4Span17_82_4_valid
    · exact cap_adv350B4Span17_78_0_valid
    · exact cap_adv350B4Span17_78_2_valid
  have hExtra : model_adv350B4Span17_82.extra.eval (chartPoint p X)≤model_adv350B4Span17_82.extra.bound := by
    simp only [model_adv350B4Span17_82,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_82.signs i (model_adv350B4Span17_82.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_82 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_82,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_82 valid_adv350B4Span17_82
private def model_adv350B4Span17_83 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 2607425586598339445214188759995406821674194884871088267323049148530414279147699903155035043266097638339898874745271031520671957677341454354162300216564411044113442214800555897516589075695537106507214212495409528391116404837654362797941650396245305346980570276012806542430440469664669897196028931032433195289694658044406198393892109268676117478327009048136812983680424098610833445769257549620928643012637519935608235478974559304175875738806114120134523216756535753324 j.val
  caps := ![cap_adv350B4Span17_77_1,cap_adv350B4Span17_77_0,cap_adv350B4Span17_77_2,cap_adv350B4Span17_77_3]
  extra := asRow 0 0

private def leaf_adv350B4Span17_83_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4395528234439797808890428001340713169465300228622948889962671333835797195424476622509709232352403731551118023637830235328738804984811574741568975983405428161996089152867160254015359489405504131606040293644367672950821687883290430655051831617478786 (-2531312558642183517/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_83_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4217866725814333710423506772412972183057735194768295975854106080262398545828457036329712202310563560153809155430141728892171266138057630951787530638484832403550871646235289060635173019620863629482824173971631021355743428279359464814163797290430594 (-6072500593156569/1250000000000000:ℚ) true)
private def leaf_adv350B4Span17_83_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4069885252696765385511081135338422939754253210828079439974367047984444993759493337657855532567060873590618395886042206171699564466500165771168512574771196892099917056832035658504796524793213321355529691806428087276211863311939752095427092155375746 (-468756020789934897/100000000000000000:ℚ) true)

private def tree_adv350B4Span17_83 : ChartTree 18 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B4Span17_83_0)
      (.leaf leaf_adv350B4Span17_83_1))
    (.leaf leaf_adv350B4Span17_83_2)

private theorem support_adv350B4Span17_83 : ∀ j, ((model_adv350B4Span17_83.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_83_0_valid : leaf_adv350B4Span17_83_0.Valid model_adv350B4Span17_83 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_83) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B4Span17_83_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_83_1_valid : leaf_adv350B4Span17_83_1.Valid model_adv350B4Span17_83 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_83) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B4Span17_83_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_83_2_valid : leaf_adv350B4Span17_83_2.Valid model_adv350B4Span17_83 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_83) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_83_2 (by decide +kernel)

private theorem valid_adv350B4Span17_83 : tree_adv350B4Span17_83.Valid model_adv350B4Span17_83 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B4Span17_83_0_valid,leaf_adv350B4Span17_83_1_valid⟩,leaf_adv350B4Span17_83_2_valid⟩

theorem middlePrimal_replay_adv350B4Span17_83 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_83.orders model_adv350B4Span17_83.signs := by
    simpa only [model_adv350B4Span17_83,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_83.orders model_adv350B4Span17_83.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_83.orders model_adv350B4Span17_83.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_83.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_77_1_valid
    · exact cap_adv350B4Span17_77_0_valid
    · exact cap_adv350B4Span17_77_2_valid
    · exact cap_adv350B4Span17_77_3_valid
  have hExtra : model_adv350B4Span17_83.extra.eval (chartPoint p X)≤model_adv350B4Span17_83.extra.bound := by
    simp only [model_adv350B4Span17_83,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_83.signs i (model_adv350B4Span17_83.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_83 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_83,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_83 valid_adv350B4Span17_83
private def model_adv350B4Span17_84 : ChartReplay 64 17 3 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 58219228670029059331782035328038597789038528183436829019502181791269983497349469230975769720953469728093327725363790738830923193468653850863719135853493839229470685466319828269754389011049954564237227654469741811115181857966679722440271514627033717338389063271356293552532779871457059565118327593958726154530619864674705439943608323362033205643199397246243117205952197392220118916963834133966813334559888577605616004166315744244996015946348 j.val
  caps := ![cap_adv350B4Span17_77_1,cap_adv350B4Span17_78_0,cap_adv350B4Span17_78_2]
  extra := asRow 0 0

private def leaf_adv350B4Span17_84_0 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 4404891871847963576712654510861006590181710253430924527918122508249582746127243527465479483831099915003345707681916307214800109796420310192864822499000505256571677385556825205806495225298693568536695131915861594290855798231651385518520018346676352 (-507340983258741423/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_84_1 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 4118385290096698634715952644944419971242899554008355413333470383965343655306375090710438704593974919553539987166295293152338924636110743036859050872981551873608777855127209096155786540213910725739087853063963180589145825676990972248600212768002176 (-2513996097692483451/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_84_2 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 3516826825651775168608003266267213031028942997808006887151234548244276249119910004701386228967086258118082604022327506835513169934061727872744364413889291226945894995067999954657375481901207844634689397583941027640128863276766861527392933710708864 (-1260021816651469251/250000000000000000:ℚ) true)

private def tree_adv350B4Span17_84 : ChartTree 17 3 :=
  .split 1 false
    (.leaf leaf_adv350B4Span17_84_0)
    (.split 2 false
      (.leaf leaf_adv350B4Span17_84_1)
      (.leaf leaf_adv350B4Span17_84_2))

private theorem support_adv350B4Span17_84 : ∀ j, ((model_adv350B4Span17_84.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_84_0_valid : leaf_adv350B4Span17_84_0.Valid model_adv350B4Span17_84 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_84) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_adv350B4Span17_84_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_84_1_valid : leaf_adv350B4Span17_84_1.Valid model_adv350B4Span17_84 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_84) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) leaf_adv350B4Span17_84_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_84_2_valid : leaf_adv350B4Span17_84_2.Valid model_adv350B4Span17_84 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_84) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true) leaf_adv350B4Span17_84_2 (by decide +kernel)

private theorem valid_adv350B4Span17_84 : tree_adv350B4Span17_84.Valid model_adv350B4Span17_84 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350B4Span17_84_0_valid,⟨leaf_adv350B4Span17_84_1_valid,leaf_adv350B4Span17_84_2_valid⟩⟩

theorem middlePrimal_replay_adv350B4Span17_84 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_84.orders model_adv350B4Span17_84.signs := by
    simpa only [model_adv350B4Span17_84,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_84.orders model_adv350B4Span17_84.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_84.orders model_adv350B4Span17_84.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_84.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_77_1_valid
    · exact cap_adv350B4Span17_78_0_valid
    · exact cap_adv350B4Span17_78_2_valid
  have hExtra : model_adv350B4Span17_84.extra.eval (chartPoint p X)≤model_adv350B4Span17_84.extra.bound := by
    simp only [model_adv350B4Span17_84,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_84.signs i (model_adv350B4Span17_84.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_84 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_84,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_84 valid_adv350B4Span17_84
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
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span17_77 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_78 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_79 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_80 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_81 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_82 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_83 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_84 p ha hb X h

#print axioms solution
