-- Prove2me | solution 1 for Hlawka350.advCommonp30
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:33:56.07188+00:00
-- url     : https://prove2.me/submissions/ec441515-31e3-432c-b500-6c307d2646ea

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerCommonN64 : Array (ℕ × ℕ) := #[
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

def supportGridAdverse375BLowerCommonN64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerCommonN64[i.val]!⟩

theorem supportGridValidAdverse375BLowerCommonN64 : supportGridAdverse375BLowerCommonN64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (7/2 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1095068271023/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1497244524377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6095068271023/5000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6095068271023/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(7/2:ℚ)) ⟨6095068271023, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13687381066423/10000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13687381066423/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(7/2:ℚ)) ⟨13687381066423, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (7/2 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(127327/100000:ℚ),(52143/25000:ℚ),(730599/1000000:ℚ),(1095068271023/5000000000000:ℚ),(1497244524377/10000000000000:ℚ)⟩
private def cap_adv350Common_95_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_95_0_valid : cap_adv350Common_95_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_95_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_95_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_95_1_valid : cap_adv350Common_95_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_95_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_95_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_95_2_valid : cap_adv350Common_95_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_95_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_95_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_95_3_valid : cap_adv350Common_95_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_95_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_95_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_95_4_valid : cap_adv350Common_95_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_95_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_95 : ChartReplay 64 10 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 2869773406525785917344250637650642496207010061813065492753973370936828474455932939418589419324782018751519248749451723502543924977208179531647559851591075816687612118802258220574795849205103600670839336196504733461677524701755727050060854350558475599423548904 j.val
  caps := ![cap_adv350Common_95_0,cap_adv350Common_95_1,cap_adv350Common_95_2,cap_adv350Common_95_3,cap_adv350Common_95_4]
  extra := asRow 0 0

private def leaf_adv350Common_95_0 : ReplayLeaf 10 5 := (decodeReplayLeaf 16 645954912712490599816729617656778290083141722192621870505094071917029858850037635706623044049455705476682032499028672879178166925159547918959359097630920421358929480975918524945429477654622611615380372964185654118975090759657185171509133124141312 (-1159193991924527073483/250000000000000000000:ℚ) true)
private def leaf_adv350Common_95_1 : ReplayLeaf 10 5 := (decodeReplayLeaf 16 942331588405643396138283856542785645164200544464251117256708436576327997228219814733557210773420370156987793746551423839000171991071881484474698095702508944428438372575321277198984095707246932149326353531227971456087436486914999147937227902947587 (-576815242661985270963/125000000000000000000:ℚ) true)
private def leaf_adv350Common_95_2 : ReplayLeaf 10 5 := (decodeReplayLeaf 16 881577407481684762577500206607018035289343376932327347389741775868718484426873887171555159890234669191530314043218817138806435406035311560526665240168355339449039638564125341643270755744350912884768471229001399476526179680870292579654632344723972 (-2314650120303007350519/500000000000000000000:ℚ) true)

private def tree_adv350Common_95 : ChartTree 10 5 :=
  .split 1 false
    (.split 0 true
      (.leaf leaf_adv350Common_95_0)
      (.leaf leaf_adv350Common_95_1))
    (.leaf leaf_adv350Common_95_2)

private theorem support_adv350Common_95 : ∀ j, ((model_adv350Common_95.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_95_0_valid : leaf_adv350Common_95_0.Valid model_adv350Common_95 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_95) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false) leaf_adv350Common_95_0 (by decide +kernel)
private theorem leaf_adv350Common_95_1_valid : leaf_adv350Common_95_1.Valid model_adv350Common_95 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_95) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv350Common_95_1 (by decide +kernel)
private theorem leaf_adv350Common_95_2_valid : leaf_adv350Common_95_2.Valid model_adv350Common_95 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_95) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350Common_95_2 (by decide +kernel)

private theorem valid_adv350Common_95 : tree_adv350Common_95.Valid model_adv350Common_95 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350Common_95_0_valid,leaf_adv350Common_95_1_valid⟩,leaf_adv350Common_95_2_valid⟩

theorem middlePrimal_replay_adv350Common_95 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_95.orders model_adv350Common_95.signs := by
    simpa only [model_adv350Common_95,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_95.orders model_adv350Common_95.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_95.orders model_adv350Common_95.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_95.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_95_0_valid
    · exact cap_adv350Common_95_1_valid
    · exact cap_adv350Common_95_2_valid
    · exact cap_adv350Common_95_3_valid
    · exact cap_adv350Common_95_4_valid
  have hExtra : model_adv350Common_95.extra.eval (chartPoint p X)≤model_adv350Common_95.extra.bound := by
    simp only [model_adv350Common_95,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_95.signs i (model_adv350Common_95.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_95 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_95,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_95 valid_adv350Common_95
private def cap_adv350Common_96_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_96_2_valid : cap_adv350Common_96_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_96_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_96_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_96_3_valid : cap_adv350Common_96_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_96_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_96_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_96_5_valid : cap_adv350Common_96_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_96_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_96 : ChartReplay 64 31 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 15005917665896832941743403905516261032995486956526551772115602332419477778020318784145334483894413312616837356032435084092664831690433285141070303833409203455592370139193079130986343205592778296368567101768281281204142165035668030364950797006586762232910263091158975225306714587783106194434151094121802454173392910376414229368381571293104659958450153550209036245623680402175753646753523991888246377704344678268902355420843025318681201968346052939042216239104903040330406246725925632884155829482051076955401532669738528967933577868900639420731807737182645200829284643009586871186552019521592075368893225279332950958837354828281594762844654261575074704790435080228746615745933168461097653584275205652518559706789492701962741952091357681226680172950895988363844574238950099132500111875226719042770408121914 j.val
  caps := ![cap_adv350Common_95_0,cap_adv350Common_95_1,cap_adv350Common_96_2,cap_adv350Common_96_3,cap_adv350Common_95_3,cap_adv350Common_96_5]
  extra := asRow 0 0

private def leaf_adv350Common_96_0 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 1912256435646287162796336685801747963915025758437287673879946337491452348228609993893997326356256754334877029946451841902291099421367925305324685589083814303407897615285258102124819914196487452715892141514231016592432396682786484205426873511735426 (-574867523605459196583/125000000000000000000:ℚ) true)
private def leaf_adv350Common_96_1 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 2142562334970240537070672288249373853741405368558417949166922406963885058422502082963718639179063930954077324255200360616380185780801489684275966010469240930303547778867686495650539375675480784580917622287248277227999999539795306247036627137269890 (-569833044715996887/125000000000000000:ℚ) true)
private def leaf_adv350Common_96_2 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 2604348277190822668116452670909184421200069150036391599550401137157486571616399668142105046182597929071993589374878184814031205121450743362353775998962597904850380980723155016704902861862198595193323232259822384122145715064206033235612901019508866 (-2260950741705406598379/500000000000000000000:ℚ) true)
private def leaf_adv350Common_96_3 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 2186340246039783380926718593294094078054471968445832632696853264869459287603746736869870551594792658637537154127740591400347574464111858098745127453389393590249387321644881081035325088688988262217917095938830639847481674676659319506583249755279490 (-57114074696242126653/12500000000000000000:ℚ) true)
private def leaf_adv350Common_96_4 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 3166531335001649495665869574538948730128510438958526250719813196282919069212847917084430511779092331220332407841495402859417860589685583880371672205450524463386992288737485194775392745153160455427071677400687306259875001615208735883696140814844034 (-2258728493572457151711/500000000000000000000:ℚ) true)
private def leaf_adv350Common_96_5 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 1886962703382520740525405635313169654674628452952299246082178459029844925228353366542269048456187249152370258204045672835543584129562166377910049897969215597203145397169739594247548959407758168386346946378217904498803546553835964478153048882835586 (-2289058607804617713/500000000000000000:ℚ) true)

private def tree_adv350Common_96 : ChartTree 31 6 :=
  .split 2 true
    (.split 1 false
      (.split 0 true
        (.split 2 false
          (.leaf leaf_adv350Common_96_0)
          (.leaf leaf_adv350Common_96_1))
        (.leaf leaf_adv350Common_96_2))
      (.split 1 true
        (.leaf leaf_adv350Common_96_3)
        (.leaf leaf_adv350Common_96_4)))
    (.leaf leaf_adv350Common_96_5)

private theorem support_adv350Common_96 : ∀ j, ((model_adv350Common_96.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_96_0_valid : leaf_adv350Common_96_0.Valid model_adv350Common_96 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_96) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_adv350Common_96_0 (by decide +kernel)
private theorem leaf_adv350Common_96_1_valid : leaf_adv350Common_96_1.Valid model_adv350Common_96 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_96) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv350Common_96_1 (by decide +kernel)
private theorem leaf_adv350Common_96_2_valid : leaf_adv350Common_96_2.Valid model_adv350Common_96 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_96) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv350Common_96_2 (by decide +kernel)
private theorem leaf_adv350Common_96_3_valid : leaf_adv350Common_96_3.Valid model_adv350Common_96 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_96) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_adv350Common_96_3 (by decide +kernel)
private theorem leaf_adv350Common_96_4_valid : leaf_adv350Common_96_4.Valid model_adv350Common_96 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_96) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true) leaf_adv350Common_96_4 (by decide +kernel)
private theorem leaf_adv350Common_96_5_valid : leaf_adv350Common_96_5.Valid model_adv350Common_96 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_96) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350Common_96_5 (by decide +kernel)

private theorem valid_adv350Common_96 : tree_adv350Common_96.Valid model_adv350Common_96 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_96_0_valid,leaf_adv350Common_96_1_valid⟩,leaf_adv350Common_96_2_valid⟩,⟨leaf_adv350Common_96_3_valid,leaf_adv350Common_96_4_valid⟩⟩,leaf_adv350Common_96_5_valid⟩

theorem middlePrimal_replay_adv350Common_96 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_96.orders model_adv350Common_96.signs := by
    simpa only [model_adv350Common_96,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_96.orders model_adv350Common_96.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_96.orders model_adv350Common_96.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_96.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_95_0_valid
    · exact cap_adv350Common_95_1_valid
    · exact cap_adv350Common_96_2_valid
    · exact cap_adv350Common_96_3_valid
    · exact cap_adv350Common_95_3_valid
    · exact cap_adv350Common_96_5_valid
  have hExtra : model_adv350Common_96.extra.eval (chartPoint p X)≤model_adv350Common_96.extra.bound := by
    simp only [model_adv350Common_96,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_96.signs i (model_adv350Common_96.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_96 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_96,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_96 valid_adv350Common_96
private def cap_adv350Common_97_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_97_2_valid : cap_adv350Common_97_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_97_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_97 : ChartReplay 64 67 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 1202361077528408708221753579367939284742905501379424658134957390579200736211038363824314751115946316964804234273019450390574323273773492158409053068125522038207352648904150942022262847188525877547964526076253781924041829825843327846191253009471031496439690456020814459899452323321917574327498009935795910142979059532890933775607263381644812546254621103597823521160611744802612649421930070915513953912872825161793251753816498399727662802661531790638270282116823208513440747615691455069006461540837104554354095306159094324922403535896352651112921808333065704328217742068967065040006160589907888221349175446583720397657839671439474774681149257279035438289963643804311466563424903578880602043674834916274827746512062985886318796137463987022912765427962529662051586788170614229520562677564858051001255650816718122441503823448505953713959166838157320971291172430785433721187119345526734576968083477769304204017002526095616286409071021847135511605822580857885132549826262422588695719748203305614587740291214157340972537118230838267658748759255519965082417957617421183712595047255129192265041393612335819993411922508047357272897831838858024010626507218175573996788174071204401334487090220362699891978612533268239169164430956845405223188776344149221379387675367333383423672609859222548948997971164511054043760807353442390746362972666403404999661774769638556663591009478729789708751250137973706920704606144468679415739332365980386142614920748630388509918567211517366686263518878952223749789836316280582934196814799920094402125837616483097652744822975723790695811863751218038998654162674255904602508015931190171203087412989549707313505369188575694136007363453705518652682356909372170465403404470018848596824222238702316975003871359478367743817342 j.val
  caps := ![cap_adv350Common_95_1,cap_adv350Common_96_2,cap_adv350Common_97_2,cap_adv350Common_95_4,cap_adv350Common_96_3,cap_adv350Common_96_5]
  extra := asRow 0 0

private def leaf_adv350Common_97_0 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 719090215950944036056013771716374031971497876757600479876403667848286037009902630882593179110397255195431062329769845473647149570451976740598572900096848201156378415123107733130843548341912272669076130097920330826243440436148958124493459647168768 (-143982639073504825491/31250000000000000000:ℚ) true)
private def leaf_adv350Common_97_1 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 1283227627116958390884630904919678556388002577171065434232389469240363240618426338162983352522924094414032887922345596875225677572249194382207401800038659152942053135358282438330394477814450692006968988262145503738596988360475317856393682410897664 (-564655793903436513/125000000000000000:ℚ) true)
private def leaf_adv350Common_97_2 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 2288915275797234923682512024949542579978843101786478117616689134131771689637879334298300570098708424129309142210771217340382837246148597550731106842993536481717802855377029609070396237007795764240744171468277695518256448065992590980059959091364099 (-1158875040534588476193/250000000000000000000:ℚ) true)
private def leaf_adv350Common_97_3 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 2230038401405444990678673932148431138686990441154307608147451701868247386631417329878287699400412673462704501538056241574677491781983368301642409899027175319232530302233203095469090846658333504101617301664518595804527627655728880411931189665956099 (-277860349802877/62500000000000:ℚ) true)
private def leaf_adv350Common_97_4 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 2508013988003918810058522922807054431183924426156434701276816968711337676456437302641092542065588844893013824737598548584931072762008140959822142347980287107626627075366236189388576863676377927306001866760673544948645799030257932696100928868155905 (-1149313014593936817129/250000000000000000000:ℚ) true)
private def leaf_adv350Common_97_5 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 2458408909540254877468333014831247135398469478606420312351163532001783265974258206051732852940293585020565915835917898497329537349817989856456385981378879863146412713315417002073410535029508276145170266229414789270148021497956236525902868680761477 (-2238565598879801411073/500000000000000000000:ℚ) true)
private def leaf_adv350Common_97_6 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 1413684438286869057604755982268022277982105779000465143217159592582472930588618096754423507492691782506680513173546048522014422774003261012460310797523767937094963193631573144997303732983371345748310757119148717519588062684578194804443150753563137 (-2314361818869735418737/500000000000000000000:ℚ) true)
private def leaf_adv350Common_97_7 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 919749133322921093818554134437824118714729186805562306266619941935964923243790290307180365853842336152458950151772449570054134993350280818467618747228237137679854437813522458923096489519013259024972002176535117616363459667108074624348079141236869 (-22784510144686881/5000000000000000:ℚ) true)
private def leaf_adv350Common_97_8 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 2363832501705150212359773366195865624098247710382622315327457746708162305597982679615929057988515576838618485619261619611835882464030883170208410426068038313992639671313478091038039978929439437561198975796604160360595452168462791582137846164718084 (-1152675026488116964149/250000000000000000000:ℚ) true)
private def leaf_adv350Common_97_9 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 2789636431511619375114400802678140034506643429126020045434351087509623863887793154786845366369447922653904834435901317307521669768637172408049694461257603455100442390679688622019690214655941287052248056078930775801962756840492792049691121488593413 (-1140147020789908921371/250000000000000000000:ℚ) true)
private def leaf_adv350Common_97_10 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 2761429115550792120597393101478905123426044778286507892512593473832411734334447562110499536922832727507284840225567037419363412506604293796943083792771053574265270966314604043825286863439355385424931557095834943157347114866259465510093566663295493 (-1138636753322700355857/250000000000000000000:ℚ) true)
private def leaf_adv350Common_97_11 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 2568659058332333823682337103425058737566934206746122590363319164874623246704314787786933468000537718150923546861906348071458983946726894166292171024932404633750003937356808476932958519978692980804917203254484570781724754608201564859695477549273216 (-226247250185350778811/50000000000000000000:ℚ) true)
private def leaf_adv350Common_97_12 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 1906587008468593567677814343439135525514869219493347323135524844349944154024884171772853478569680606726491063384441440332139442148477699739296988676112845188959143215855436405916915253145842788143058554880906348842214595830220515032646216739553796 (-229268888637395054409/50000000000000000000:ℚ) true)
private def leaf_adv350Common_97_13 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 2942290125039058179077040312974970924059661927058590002088109654412247205635896550556610645579938612114540787821469556678275289687241394763530991417346930792182478093965142909261648576611866379354729407073521846876392770495056112082803814275580421 (-1149182888974065813/250000000000000000:ℚ) true)
private def leaf_adv350Common_97_14 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 1462888758664344691131815512451324069311558480632176432349083012710674337260617182619209045545533840984717306713548321759901395702164588049038820995533129307908158549579252232415822597942441328688126126174530436291310024730451880676143860212818049 (-289822026375086061/62500000000000000:ℚ) true)
private def leaf_adv350Common_97_15 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 2001727879353600514881574914549575198676693773562712588546951320035636730875593236659270907417647589083283285952288567744540598521833763591981584814528779455419359624109023413584096156440262258309655354354073233168365686700593063737912888561614977 (-2301258327265623669/500000000000000000:ℚ) true)
private def leaf_adv350Common_97_16 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 1818905067087773397318076709080713066977539613403729903927316551941465721334237942213204662369870491102340016582108445254494255234516037163505514679614770714952830326735574660045609692315529309997314747614806874956236041603610949720295110993424645 (-46130221214352981/10000000000000000:ℚ) true)

private def tree_adv350Common_97 : ChartTree 67 6 :=
  .split 1 false
    (.split 2 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv350Common_97_0)
          (.leaf leaf_adv350Common_97_1))
        (.split 1 true
          (.leaf leaf_adv350Common_97_2)
          (.leaf leaf_adv350Common_97_3)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv350Common_97_4)
          (.leaf leaf_adv350Common_97_5))
        (.split 1 true
          (.leaf leaf_adv350Common_97_6)
          (.leaf leaf_adv350Common_97_7))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv350Common_97_8)
        (.split 2 true
          (.leaf leaf_adv350Common_97_9)
          (.leaf leaf_adv350Common_97_10)))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv350Common_97_11)
          (.leaf leaf_adv350Common_97_12))
        (.split 2 true
          (.leaf leaf_adv350Common_97_13)
          (.split 0 false
            (.leaf leaf_adv350Common_97_14)
            (.split 0 true
              (.leaf leaf_adv350Common_97_15)
              (.leaf leaf_adv350Common_97_16))))))

private theorem support_adv350Common_97 : ∀ j, ((model_adv350Common_97.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_97_0_valid : leaf_adv350Common_97_0.Valid model_adv350Common_97 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false) leaf_adv350Common_97_0 (by decide +kernel)
private theorem leaf_adv350Common_97_1_valid : leaf_adv350Common_97_1.Valid model_adv350Common_97 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv350Common_97_1 (by decide +kernel)
private theorem leaf_adv350Common_97_2_valid : leaf_adv350Common_97_2.Valid model_adv350Common_97 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_adv350Common_97_2 (by decide +kernel)
private theorem leaf_adv350Common_97_3_valid : leaf_adv350Common_97_3.Valid model_adv350Common_97 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_adv350Common_97_3 (by decide +kernel)
private theorem leaf_adv350Common_97_4_valid : leaf_adv350Common_97_4.Valid model_adv350Common_97 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv350Common_97_4 (by decide +kernel)
private theorem leaf_adv350Common_97_5_valid : leaf_adv350Common_97_5.Valid model_adv350Common_97 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv350Common_97_5 (by decide +kernel)
private theorem leaf_adv350Common_97_6_valid : leaf_adv350Common_97_6.Valid model_adv350Common_97 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350Common_97_6 (by decide +kernel)
private theorem leaf_adv350Common_97_7_valid : leaf_adv350Common_97_7.Valid model_adv350Common_97 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350Common_97_7 (by decide +kernel)
private theorem leaf_adv350Common_97_8_valid : leaf_adv350Common_97_8.Valid model_adv350Common_97 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv350Common_97_8 (by decide +kernel)
private theorem leaf_adv350Common_97_9_valid : leaf_adv350Common_97_9.Valid model_adv350Common_97 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv350Common_97_9 (by decide +kernel)
private theorem leaf_adv350Common_97_10_valid : leaf_adv350Common_97_10.Valid model_adv350Common_97 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv350Common_97_10 (by decide +kernel)
private theorem leaf_adv350Common_97_11_valid : leaf_adv350Common_97_11.Valid model_adv350Common_97 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_adv350Common_97_11 (by decide +kernel)
private theorem leaf_adv350Common_97_12_valid : leaf_adv350Common_97_12.Valid model_adv350Common_97 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true) leaf_adv350Common_97_12 (by decide +kernel)
private theorem leaf_adv350Common_97_13_valid : leaf_adv350Common_97_13.Valid model_adv350Common_97 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_adv350Common_97_13 (by decide +kernel)
private theorem leaf_adv350Common_97_14_valid : leaf_adv350Common_97_14.Valid model_adv350Common_97 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_adv350Common_97_14 (by decide +kernel)
private theorem leaf_adv350Common_97_15_valid : leaf_adv350Common_97_15.Valid model_adv350Common_97 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv350Common_97_15 (by decide +kernel)
private theorem leaf_adv350Common_97_16_valid : leaf_adv350Common_97_16.Valid model_adv350Common_97 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_97) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_adv350Common_97_16 (by decide +kernel)

private theorem valid_adv350Common_97 : tree_adv350Common_97.Valid model_adv350Common_97 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_97_0_valid,leaf_adv350Common_97_1_valid⟩,⟨leaf_adv350Common_97_2_valid,leaf_adv350Common_97_3_valid⟩⟩,⟨⟨leaf_adv350Common_97_4_valid,leaf_adv350Common_97_5_valid⟩,⟨leaf_adv350Common_97_6_valid,leaf_adv350Common_97_7_valid⟩⟩⟩,⟨⟨leaf_adv350Common_97_8_valid,⟨leaf_adv350Common_97_9_valid,leaf_adv350Common_97_10_valid⟩⟩,⟨⟨leaf_adv350Common_97_11_valid,leaf_adv350Common_97_12_valid⟩,⟨leaf_adv350Common_97_13_valid,⟨leaf_adv350Common_97_14_valid,⟨leaf_adv350Common_97_15_valid,leaf_adv350Common_97_16_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_97 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_97.orders model_adv350Common_97.signs := by
    simpa only [model_adv350Common_97,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_97.orders model_adv350Common_97.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_97.orders model_adv350Common_97.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_97.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_95_1_valid
    · exact cap_adv350Common_96_2_valid
    · exact cap_adv350Common_97_2_valid
    · exact cap_adv350Common_95_4_valid
    · exact cap_adv350Common_96_3_valid
    · exact cap_adv350Common_96_5_valid
  have hExtra : model_adv350Common_97.extra.eval (chartPoint p X)≤model_adv350Common_97.extra.bound := by
    simp only [model_adv350Common_97,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_97.signs i (model_adv350Common_97.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_97 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_97,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_97 valid_adv350Common_97

private def model_adv350Common_98 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 80668647548276440106600724044126399257793999435325811867249076624736643562016 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_98_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 14 119229883691826682318809374848752898003109245566208384909890241435622864033753336465615909519654848127679772827049273050764759307114077977527055963320180351052646547804353628707502408970225285958314644143077431681024 (-459755570201187916947/100000000000000000000:ℚ) true)

private def tree_adv350Common_98 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_98_0

private theorem support_adv350Common_98 : ∀ j, ((model_adv350Common_98.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_98_0_valid : leaf_adv350Common_98_0.Valid model_adv350Common_98 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_98) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_98_0 (by decide +kernel)

private theorem valid_adv350Common_98 : tree_adv350Common_98.Valid model_adv350Common_98 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_98_0_valid

theorem middlePrimal_replay_adv350Common_98 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_98.orders model_adv350Common_98.signs := by
    simpa only [model_adv350Common_98,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_98.orders model_adv350Common_98.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_98.orders model_adv350Common_98.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_98.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_98.extra.eval (chartPoint p X)≤model_adv350Common_98.extra.bound := by
    simp only [model_adv350Common_98,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_98.signs i (model_adv350Common_98.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_98 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_98,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_98 valid_adv350Common_98

private def model_adv350Common_99 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 80668647548276440106600724044126399257793999435325811867249076624736643562016 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_99_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 14 119229883691826682318809374848752898003109245566208384909890241171493258213552504239135829573885061602220753067925632380044709002027506014823000350592123862479064357480760651231236025550460974369239018384978123661312 (-1149388925103103935069/250000000000000000000:ℚ) true)

private def tree_adv350Common_99 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_99_0

private theorem support_adv350Common_99 : ∀ j, ((model_adv350Common_99.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_99_0_valid : leaf_adv350Common_99_0.Valid model_adv350Common_99 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_99) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_99_0 (by decide +kernel)

private theorem valid_adv350Common_99 : tree_adv350Common_99.Valid model_adv350Common_99 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_99_0_valid

theorem middlePrimal_replay_adv350Common_99 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_99.orders model_adv350Common_99.signs := by
    simpa only [model_adv350Common_99,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_99.orders model_adv350Common_99.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_99.orders model_adv350Common_99.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_99.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_99.extra.eval (chartPoint p X)≤model_adv350Common_99.extra.bound := by
    simp only [model_adv350Common_99,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_99.signs i (model_adv350Common_99.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_99 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_99,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_99 valid_adv350Common_99

private def model_adv350Common_100 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 89688147420415685109137323526376834816920502827877445068730349710274289433750910758287883076823065510701932077550462285891824429587967084287527678182905571 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_100_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 1944938744652586840710829664553475898747064360071300470720058235124215999240277281089583016626706106342560070962545319286353582023993462634583545034143947988207726472813084881617260902590063848915670682039360117872675966336957750573230715701481472 (-2314203890055890783943/500000000000000000000:ℚ) true)

private def tree_adv350Common_100 : ChartTree 6 0 :=
  .leaf leaf_adv350Common_100_0

private theorem support_adv350Common_100 : ∀ j, ((model_adv350Common_100.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_100_0_valid : leaf_adv350Common_100_0.Valid model_adv350Common_100 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_100) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_100_0 (by decide +kernel)

private theorem valid_adv350Common_100 : tree_adv350Common_100.Valid model_adv350Common_100 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_100_0_valid

theorem middlePrimal_replay_adv350Common_100 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_100.orders model_adv350Common_100.signs := by
    simpa only [model_adv350Common_100,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_100.orders model_adv350Common_100.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_100.orders model_adv350Common_100.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_100.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_100.extra.eval (chartPoint p X)≤model_adv350Common_100.extra.bound := by
    simp only [model_adv350Common_100,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_100.signs i (model_adv350Common_100.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_100 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_100,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_100 valid_adv350Common_100

private def model_adv350Common_101 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 80668647548276440106600724044126399257793999435325811867249076624736643562016 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_101_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 14 119229883691826682318809374848752898003109245566208384909890241171493258213552486317526384789596736450327151865152221011628849925822942625320469808505757744236541276931730691547003420861750378562976471689881932767232 (-1149388925261042685069/250000000000000000000:ℚ) true)

private def tree_adv350Common_101 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_101_0

private theorem support_adv350Common_101 : ∀ j, ((model_adv350Common_101.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_101_0_valid : leaf_adv350Common_101_0.Valid model_adv350Common_101 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_101) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_101_0 (by decide +kernel)

private theorem valid_adv350Common_101 : tree_adv350Common_101.Valid model_adv350Common_101 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_101_0_valid

theorem middlePrimal_replay_adv350Common_101 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_101.orders model_adv350Common_101.signs := by
    simpa only [model_adv350Common_101,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_101.orders model_adv350Common_101.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_101.orders model_adv350Common_101.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_101.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_101.extra.eval (chartPoint p X)≤model_adv350Common_101.extra.bound := by
    simp only [model_adv350Common_101,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_101.signs i (model_adv350Common_101.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_101 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_101,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_101 valid_adv350Common_101
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 7) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 7 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 7 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_95 p ha hb X h
  · exact middlePrimal_replay_adv350Common_96 p ha hb X h
  · exact middlePrimal_replay_adv350Common_97 p ha hb X h
  · exact middlePrimal_replay_adv350Common_98 p ha hb X h
  · exact middlePrimal_replay_adv350Common_99 p ha hb X h
  · exact middlePrimal_replay_adv350Common_100 p ha hb X h
  · exact middlePrimal_replay_adv350Common_101 p ha hb X h

#print axioms solution
