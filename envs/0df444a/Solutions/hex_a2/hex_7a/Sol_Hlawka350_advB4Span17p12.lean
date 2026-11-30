-- Prove2me | solution 1 for Hlawka350.advB4Span17p12
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:29:17.624163+00:00
-- url     : https://prove2.me/submissions/0315b9ae-d26c-4300-a4ee-840ce520168f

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
private def cap_adv350B4Span17_22_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_22_0_valid : cap_adv350B4Span17_22_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_22_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_22_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_22_1_valid : cap_adv350B4Span17_22_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_22_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_22_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(4047423/100000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_22_2_valid : cap_adv350B4Span17_22_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_22_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_22_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_22_3_valid : cap_adv350B4Span17_22_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_22_3) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_22_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3963299/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_22_4_valid : cap_adv350B4Span17_22_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_22_4) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_22_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3963299/20000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_22_5_valid : cap_adv350B4Span17_22_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_22_5) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_22 : ChartReplay 64 19 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 435109410567685202357368307715149590794287969618731149269322043580580742523075929019380169396122879589045527155827761067066430354916518886239291178814907728931869911711611258642198228013880375944447368989675690536925552567968293644614539444901954415607683439768914683324649113232657074612374155794426560042120179534523822929124342379938866823227166921994970888157373123976956022515210200192855951364259206793855913438504577190581729017597979376893038140416501278003332244834442379640136699287 j.val
  caps := ![cap_adv350B4Span17_22_0,cap_adv350B4Span17_22_1,cap_adv350B4Span17_22_2,cap_adv350B4Span17_22_3,cap_adv350B4Span17_22_4,cap_adv350B4Span17_22_5]
  extra := asRow 0 0

private def leaf_adv350B4Span17_22_0 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 4403964184339989372000107218628532350107211161637178471774153376995874102687351631831047367637452200071065862694727678228872211608859731650182226423645713025068744245715697042958822128866548685366209191812333490422556915119732870221880549214851200 (-634042677518312187/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_22_1 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 4213352141433166317710132999810573222297651002779474884232708790335619155643119840250544892035614994522672337705328059285265008214059299760262771024949784167370549610763623379827302664227802211728813774205561567556835810847142949301918892687372418 (-4852800769929243/1000000000000000:ℚ) true)
private def leaf_adv350B4Span17_22_2 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 4134097971216083658051692614110922042184671939738870752056345576353407408842026477088764659058540382191475852813942156046334162185918692749977067620729521797683366468571135671349958817278221405718289130090942133056537425832850182178709365222686848 (-595189799148857241/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_22_3 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 4008507586376400297461563982792046647401934701970800764151723127218023296277443116531247664599081882849489566251601303231878779669773716887905006839885126507669895705192421080224456507945369298134182573812538988182684688461084861663000572061659266 (-1154216872770489933/250000000000000000:ℚ) true)

private def tree_adv350B4Span17_22 : ChartTree 19 6 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.leaf leaf_adv350B4Span17_22_0)
        (.leaf leaf_adv350B4Span17_22_1))
      (.leaf leaf_adv350B4Span17_22_2))
    (.leaf leaf_adv350B4Span17_22_3)

private theorem support_adv350B4Span17_22 : ∀ j, ((model_adv350B4Span17_22.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_22_0_valid : leaf_adv350B4Span17_22_0.Valid model_adv350B4Span17_22 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B4Span17_22_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_22_1_valid : leaf_adv350B4Span17_22_1.Valid model_adv350B4Span17_22 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_22_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_22_2_valid : leaf_adv350B4Span17_22_2.Valid model_adv350B4Span17_22 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_22) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv350B4Span17_22_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_22_3_valid : leaf_adv350B4Span17_22_3.Valid model_adv350B4Span17_22 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_22) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_22_3 (by decide +kernel)

private theorem valid_adv350B4Span17_22 : tree_adv350B4Span17_22.Valid model_adv350B4Span17_22 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B4Span17_22_0_valid,leaf_adv350B4Span17_22_1_valid⟩,leaf_adv350B4Span17_22_2_valid⟩,leaf_adv350B4Span17_22_3_valid⟩

theorem middlePrimal_replay_adv350B4Span17_22 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_22.orders model_adv350B4Span17_22.signs := by
    simpa only [model_adv350B4Span17_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_22.orders model_adv350B4Span17_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_22.orders model_adv350B4Span17_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_22.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_22_0_valid
    · exact cap_adv350B4Span17_22_1_valid
    · exact cap_adv350B4Span17_22_2_valid
    · exact cap_adv350B4Span17_22_3_valid
    · exact cap_adv350B4Span17_22_4_valid
    · exact cap_adv350B4Span17_22_5_valid
  have hExtra : model_adv350B4Span17_22.extra.eval (chartPoint p X)≤model_adv350B4Span17_22.extra.bound := by
    simp only [model_adv350B4Span17_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_22.signs i (model_adv350B4Span17_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_22 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_22 valid_adv350B4Span17_22
private def cap_adv350B4Span17_23_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_23_3_valid : cap_adv350B4Span17_23_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_23_3) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_23_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3841571/100000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_23_4_valid : cap_adv350B4Span17_23_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_23_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_23_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1363061561117/2000000000000:ℚ),(35791419/100000000:ℚ),(35791419/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_23_7_valid : cap_adv350B4Span17_23_7.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_23_7) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_23 : ChartReplay 64 53 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 6920439603662148623521217858934741528300493992888498473368938377121841525524050718758530983340045198642862441322046728750415128429303296461748176667588933434833402313301066730688349110048916485624696160096705917389622118106872781305028826510891672323972596435937863006833090148514151820074842144615584309620591556262938951981505362007934812862501547426481686296533706559119093559162850763669843625322977136152487916627826203993837000080046456779083623668966328094436001604473287246028631602389650665284292562760556732864587477878912854272827327338643680024072483703455324950289254150151115729197214090323072142586068464123880051073310611307297560339976243093939701633168225204893827290677297376635988480991162582155689437561977022264327836644535713678455035483866688458466768593377062092307319322006019669337722435434394613942576891098464224367468190574659110573060487984772754698793296918172761617346130833506726083465763283302203172429416656456961689048082386912716827141074609337264168132260444842308485607255802515362103392414331510664207572230112222540819020041308189506605792410867733480812915673798567392687875006743472685828978295858149531286650328949089834050366035694111580468982140920446788459474115318855148016153283322293494042048780384197392602465177656542028134461985444990912073623198314024884621809224622312335265741278409227025345506038213872743561067116 j.val
  caps := ![cap_adv350B4Span17_22_2,cap_adv350B4Span17_22_1,cap_adv350B4Span17_22_3,cap_adv350B4Span17_23_3,cap_adv350B4Span17_23_4,cap_adv350B4Span17_22_5,cap_adv350B4Span17_22_0,cap_adv350B4Span17_23_7,cap_adv350B4Span17_22_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_23_0 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 4420696186071938368021049650720357927435924173772026858205267277963751456869739156165285344704130663409610582430466939829895834684598166573062426131308713995899101012608802837441447327025781421653181895009541335614417491672860127813314329949929728 (-2545806405658372347/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_23_1 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 4248250861971250873820798737629891179411016623296168686107331416776954478224800430340184324923154351252668547153471189377855620390139720005877481987884822689606725365268734708054860310120942726619073965879965920775385800027718234662079027281559808 (-2446497958368944974143/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_23_2 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 4257546048043754403251253525541927273420237183020120839855988996626373585030966210416482188429423377006656572251102506505473203945928573149771378550692530368940810995563288904284987093212018759473436439242855812941028927972945107106603779286532352 (-2451850917357868617/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_23_3 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 4232963423053550252482567311671286215706798170844265445973099211524878905216843424272852668822848936304137916213839715778742383049891200567933667487280697222784070160892759044512781492215807444367049418555302389644280138271024757285376754159091968 (-1218847079947163433/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_23_4 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 4257948290805030701327785898852599889018684942313797674559247235348847677762538785158278112977638240821627434040172845766718315428965423254321055735796454422455173432834817198675262666158924569144847040006364831983568086429399332746642461525442816 (-49041650983467489/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_23_5 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 4130638730353576191618355012322635455628119951234849551229264908552679067694924413530059925358620407585438158331223106363429424581827794273052724147640269098937489527367913842583178033847385033272843887090573496737395151900211047511616353409859840 (-635653485205897133487/125000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_23_6 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 4252199785143672912330764480652263932501081584956444630474499782704180325905075086626182762603029986267119774234326230751288367727395583734467203577723953761846695042170564893871802775531226608234633383174972383211729081112333579876858166628614272 (-1224386033418987033/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_23_7 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 4358020496973260992426027459930058686231688361531859124117185449946249903169403613023949128433989297140656851799270275618374518465135822155086797442316325898279795540285375483958253700751075243616756180612175708117623527670988271393619490209988871 (-15705123514856521983/3125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_23_8 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 4245603816522985622199893292476059244228979362723888057646524680023059928805666177150454867890443238248409239967835399183012989437621743199217741142554471623886547362370211063485840969839288393905207869405854145063864226099726664965741302683697416 (-2444973589171845483/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_23_9 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3336936767624502916858671853942111881309790744405284032224418874082185941512872291138459637660106744694404303729689998374131782499692452941666172825057960275585173818855050783276908517602965210390414058733385002028184437918795664635666012372631816 (-5092278296209212681/1000000000000000000:ℚ) true)

private def tree_adv350B4Span17_23 : ChartTree 53 9 :=
  .split 0 false
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv350B4Span17_23_0)
            (.leaf leaf_adv350B4Span17_23_1))
          (.leaf leaf_adv350B4Span17_23_2))
        (.leaf leaf_adv350B4Span17_23_3))
      (.split 2 true
        (.leaf leaf_adv350B4Span17_23_4)
        (.leaf leaf_adv350B4Span17_23_5)))
    (.split 2 true
      (.split 0 true
        (.leaf leaf_adv350B4Span17_23_6)
        (.leaf leaf_adv350B4Span17_23_7))
      (.split 2 false
        (.leaf leaf_adv350B4Span17_23_8)
        (.leaf leaf_adv350B4Span17_23_9)))

private theorem support_adv350B4Span17_23 : ∀ j, ((model_adv350B4Span17_23.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_23_0_valid : leaf_adv350B4Span17_23_0.Valid model_adv350B4Span17_23 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_23) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_adv350B4Span17_23_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_23_1_valid : leaf_adv350B4Span17_23_1.Valid model_adv350B4Span17_23 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_23) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B4Span17_23_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_23_2_valid : leaf_adv350B4Span17_23_2.Valid model_adv350B4Span17_23 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B4Span17_23_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_23_3_valid : leaf_adv350B4Span17_23_3.Valid model_adv350B4Span17_23 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B4Span17_23_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_23_4_valid : leaf_adv350B4Span17_23_4.Valid model_adv350B4Span17_23 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false) leaf_adv350B4Span17_23_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_23_5_valid : leaf_adv350B4Span17_23_5.Valid model_adv350B4Span17_23 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true) leaf_adv350B4Span17_23_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_23_6_valid : leaf_adv350B4Span17_23_6.Valid model_adv350B4Span17_23 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false) leaf_adv350B4Span17_23_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_23_7_valid : leaf_adv350B4Span17_23_7.Valid model_adv350B4Span17_23 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true) leaf_adv350B4Span17_23_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_23_8_valid : leaf_adv350B4Span17_23_8.Valid model_adv350B4Span17_23 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 2 false false) leaf_adv350B4Span17_23_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_23_9_valid : leaf_adv350B4Span17_23_9.Valid model_adv350B4Span17_23 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 2 false true) leaf_adv350B4Span17_23_9 (by decide +kernel)

private theorem valid_adv350B4Span17_23 : tree_adv350B4Span17_23.Valid model_adv350B4Span17_23 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B4Span17_23_0_valid,leaf_adv350B4Span17_23_1_valid⟩,leaf_adv350B4Span17_23_2_valid⟩,leaf_adv350B4Span17_23_3_valid⟩,⟨leaf_adv350B4Span17_23_4_valid,leaf_adv350B4Span17_23_5_valid⟩⟩,⟨⟨leaf_adv350B4Span17_23_6_valid,leaf_adv350B4Span17_23_7_valid⟩,⟨leaf_adv350B4Span17_23_8_valid,leaf_adv350B4Span17_23_9_valid⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span17_23 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_23.orders model_adv350B4Span17_23.signs := by
    simpa only [model_adv350B4Span17_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_23.orders model_adv350B4Span17_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_23.orders model_adv350B4Span17_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_23.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_22_2_valid
    · exact cap_adv350B4Span17_22_1_valid
    · exact cap_adv350B4Span17_22_3_valid
    · exact cap_adv350B4Span17_23_3_valid
    · exact cap_adv350B4Span17_23_4_valid
    · exact cap_adv350B4Span17_22_5_valid
    · exact cap_adv350B4Span17_22_0_valid
    · exact cap_adv350B4Span17_23_7_valid
    · exact cap_adv350B4Span17_22_4_valid
  have hExtra : model_adv350B4Span17_23.extra.eval (chartPoint p X)≤model_adv350B4Span17_23.extra.bound := by
    simp only [model_adv350B4Span17_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_23.signs i (model_adv350B4Span17_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_23 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_23 valid_adv350B4Span17_23
private def model_adv350B4Span17_24 : ChartReplay 64 25 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 96540256482147294792649509276638729237246700792654509177073588785610958900023051397218277701728796083289485619064480253101735460076292822385617595394787073322560461615010709679585287103482576211998650524535703252706684771725279339736261516140379936478504188816730013495509589591046061884465905343095623636922043888341823009203254992069099101606540905028218833825052397629449628739670304611716768234189761271847267413579288941358231360283862770687051389715121213093105244855623002648225754876854544776982715368713587020925680002693070613739053541462003856073024048309169236821305295810149990879912345199654498087563171231680252438057426871739513452 j.val
  caps := ![cap_adv350B4Span17_22_2,cap_adv350B4Span17_22_1,cap_adv350B4Span17_23_4,cap_adv350B4Span17_22_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_24_0 : ReplayLeaf 25 4 := (decodeReplayLeaf 16 4418038513475670400456038257103862179775206612310390862191272714353948390203919135318000967521323775484926674452003818831825674255416081630825019076397450454064321579585205498154220437991999132017379487271773308247136624429727980757051501562724608 (-2544275851353757281/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_24_1 : ReplayLeaf 25 4 := (decodeReplayLeaf 16 4085975458039548784303929683315637273203979202398736578210411805222629888519457881460402449674918196576869687447696681073650438575281880832791428377775632336656228867884594166693750810198901513587449692823291507184529743885823185627067823048261888 (-2353046240553679899/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_24_2 : ReplayLeaf 25 4 := (decodeReplayLeaf 16 4186465274658568925275767641206011596696952259207168135652670907450264993482418209326166271553669364923313781198314767375223949394515900573744845294192803582509543413045680989510411912451117025231223180167830334099760717205431399865446406771945600 (-482183331667892883/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_24_3 : ReplayLeaf 25 4 := (decodeReplayLeaf 16 4265224787601842715691312997602138489077641681196725565155133638301976911718397485626380527288767060566262575468673195211690169230793982542247850515489754145693448751667900896709292950209735429034653779485875197252922549528881680037332623071129732 (-2456272968915680883/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_24 : ChartTree 25 4 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.leaf leaf_adv350B4Span17_24_0)
        (.leaf leaf_adv350B4Span17_24_1))
      (.leaf leaf_adv350B4Span17_24_2))
    (.leaf leaf_adv350B4Span17_24_3)

private theorem support_adv350B4Span17_24 : ∀ j, ((model_adv350B4Span17_24.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_24_0_valid : leaf_adv350B4Span17_24_0.Valid model_adv350B4Span17_24 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_24) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_adv350B4Span17_24_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_24_1_valid : leaf_adv350B4Span17_24_1.Valid model_adv350B4Span17_24 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_24) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv350B4Span17_24_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_24_2_valid : leaf_adv350B4Span17_24_2.Valid model_adv350B4Span17_24 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_24) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_adv350B4Span17_24_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_24_3_valid : leaf_adv350B4Span17_24_3.Valid model_adv350B4Span17_24 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_24) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B4Span17_24_3 (by decide +kernel)

private theorem valid_adv350B4Span17_24 : tree_adv350B4Span17_24.Valid model_adv350B4Span17_24 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B4Span17_24_0_valid,leaf_adv350B4Span17_24_1_valid⟩,leaf_adv350B4Span17_24_2_valid⟩,leaf_adv350B4Span17_24_3_valid⟩

theorem middlePrimal_replay_adv350B4Span17_24 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_24.orders model_adv350B4Span17_24.signs := by
    simpa only [model_adv350B4Span17_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_24.orders model_adv350B4Span17_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_24.orders model_adv350B4Span17_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_24.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_22_2_valid
    · exact cap_adv350B4Span17_22_1_valid
    · exact cap_adv350B4Span17_23_4_valid
    · exact cap_adv350B4Span17_22_4_valid
  have hExtra : model_adv350B4Span17_24.extra.eval (chartPoint p X)≤model_adv350B4Span17_24.extra.bound := by
    simp only [model_adv350B4Span17_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_24.signs i (model_adv350B4Span17_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_24 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_24 valid_adv350B4Span17_24
private def cap_adv350B4Span17_25_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(127741/20000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_25_1_valid : cap_adv350B4Span17_25_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_25_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_25_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127741/20000000:ℚ),(127741/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_25_2_valid : cap_adv350B4Span17_25_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_25_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_25_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9829564111137/10000000000000:ℚ),(7456141/100000000:ℚ),(635967/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_25_3_valid : cap_adv350B4Span17_25_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_25_3) (p:=(37/10:ℚ)) (caps:=![⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_25_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(307173878493/312500000000:ℚ),(7456141/100000000:ℚ),(4030653/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_25_4_valid : cap_adv350B4Span17_25_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_25_4) (p:=(37/10:ℚ)) (caps:=![⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_25_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(127741/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_25_5_valid : cap_adv350B4Span17_25_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_25_5) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_25_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(307173878493/312500000000:ℚ),(4030653/100000000:ℚ),(7456141/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_25_6_valid : cap_adv350B4Span17_25_6.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_25_6) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_25 : ChartReplay 64 102 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 2085207792139940152696815242173790106412335133824619425188157175747070558491766281570409933180387810140693123011054685179854789183012644773211643874515640032725236775018160229018870629611503501379356951487986347475512956264077800385871878625026217633899435891512453666926639085708021159294546839590953732176548862765955333913913160311521355861086709032980329112807553962445083774549340130299478893159969849143135410163447689201054444383707537075212262559403842270947762871578626120352836590781836561026694243265366361450372948693214239964617916840784501242008872951625822813297640258702785620294433589709858212745788454812794382710047442901985590405416565533371052907541731785480602642743979562218655627423847765920556430255677515912174970765189107063682112037747133840187816310817101544490420365355912390781298282914230817253887934889299699310314326909575409835472324816451932913781050187861920886143894553588767097219745169214957688567277377939779100327757611861687626038386638071790293385667454016114859935638678852715270575873843807767498670504372594203763262328201232345619795376566442923250383492087162166595410720423916894002029352975533771697812600660111060095309984927763512936067168047136896523795309733234582475303632398552401028345402480309865667219832004716407407817401454192745913893486194186852995514789622676420795793806906262959469670459928668366312488267252238547857606862591322712856368303028380703304933806007825150810997332642270820365483237329649327006947080406827667946202288013279236798196950614310801286583654844829936593006574728775307467800511639414670425293478368775867748027288970147776485536103519667617002446726708789727905111061066701298855366223453587103387129572794290957665438247506580396887872964011396886261785660702434419709444934457705061964599747124485114977119682278845374057244159797543088961755074381814024851237547505153345306143334154263089032361300023385911047389159694060128272961999406482088951943227058619577343770259796687405484539085170235508052967571272331025908950276174411739332223423284950778743604853627907462279639104547518407774492376684015372349189174168916216605337957197363066229701134278337794032475981609850322723315536651545048980094833216344914589580239404479683357107099019428057399940763260619243498228998121379153629439831366968194891083386212555521832010444633596937867576040359623313670643710165528120395175359761659785723708467718410125933265799730189720910045998148533509064424490407339074844765209078797550848071392243659857861356804297051751537210527693097558318415991788121390546908133652677835124907990195776574119522782487404806096001978498479045525756000080590185 j.val
  caps := ![cap_adv350B4Span17_22_1,cap_adv350B4Span17_25_1,cap_adv350B4Span17_25_2,cap_adv350B4Span17_25_3,cap_adv350B4Span17_25_4,cap_adv350B4Span17_25_5,cap_adv350B4Span17_25_6,cap_adv350B4Span17_23_4,cap_adv350B4Span17_22_4,cap_adv350B4Span17_22_3,cap_adv350B4Span17_23_3,cap_adv350B4Span17_22_2,cap_adv350B4Span17_23_7,cap_adv350B4Span17_22_0]
  extra := asRow 0 0

private def leaf_adv350B4Span17_25_0 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 4421209935746446070624799343784963924321155758447901173633798445833291280991202222580421486302153724131404823708176851701829926017181639465902322280790930980945166127754052332270574021094112326828974700222428421860409286654441051047878874233995520 (-2546102251030391709/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_25_1 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 4396122052381363736807830404431802503828322532032667342036415684113982546531826122754343534285125557420982091963324753112914480001616837578842571323205284897105269144211772243623273698631131240225569093720768365021489317349624953716504945003901058 (-632913635665754709/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_25_2 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 4398641754382119040145577360637994391888821427639428411579103860878104692340382890813200963357522480323973506339225619239444404021180043176209379166942506560380339470622733345025351395308454396461272958677041430254040893072668254599003304443121794 (-50662112069695959/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_25_3 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 4387969571235364036025280517148704011433293261111823322676052633649670426948212478693853693919196765025519207242781506509503033713808459531831903842551432717020366447791957104721170152511936228542101149055997764329729099699177571824162497821311232 (-1263479867455647099/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_25_4 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 4181623645007013465049789938826119994187443306195106385062006089083112115464352807923840416093596526111179362071625558191360174584816294986709979216985586321663943582709110428660007880878097146503626129082059598674307929997830554534409059278684290 (-2408128413864915483/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_25_5 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 4286759947667700629026262474252672166638737648262885156681355147154703245628434370920504876808020153738059899500978622008217726444020571931038526334630800586284883457057015405328773500232644020238026680251074954298797727675780816449707327617634432 (-2468674707231772533/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_25_6 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 4284790539186177298850310740081792579734667095146575346299559710166343039684294770618557692922337898996359204024129806160820167773697783882515782849348737669897882006973583541577288124984036803580133220864101237205330195643321889954275504199721092 (-1233770267959527207/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_25_7 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 4380735895593738224373239772352411337351962588903969635217403627256080820304850104631807342048242157726340438550936708490984908226962103669728965576499055697551916866138096272870508630798990939721030486494534807879393729629986549711794621118579210 (-6306984812022861/1250000000000000:ℚ) true)
private def leaf_adv350B4Span17_25_8 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 4369749195750588179683270144015835215078205220411109609660641462952473944385274164874771829358304700087973570863825900543091047330570840597409689462262959640946345089284112053953083846231973199326588311627453751067745422628851416618586575091445893 (-629116708756208367/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_25_9 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 4109728983157045345188615887932214108616546340861732056090022507721848042895204795033368645227232257263259705230400479934504111309710302715705376331527301352639458884865103703340461598007175344997466314213409211583162950265773099802902812592079372 (-1225022362416271623/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_25_10 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 3639792018418620380732464144782347773477009299328012006029245308415316010532969636430030563728321766112627582517600524360887479909401686275760290435752826869029063318411499300432025906550421087679117754446620472907743368679055655100214657931182604 (-1220686990410554451/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_25_11 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 4405845632334248057346914237664973146302843926132141737102757597730459338449457220506079353216410520060822355721662150907496696298385723817773828241252990281071244290951257562101438772807926850024344959637047579028288700391475851914972011245056269 (-2540995735798036718427/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_25_12 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 4051184024811812081545225092809937759271909111965496999625726116043571523825112702700407478789014773133721369017672799699074039711359365337634349870273866472491411292033587434003734356398587049968768611786891466603374219783589956642856999573422592 (-78153420806764478037/15625000000000000000:ℚ) true)
private def leaf_adv350B4Span17_25_13 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 3112422742102653652123063947764853202460722339569746504201288157766931548641409742026464559342358711873894162018802834256382817709811061189918215815569843516345838518957650530334863033410196343306034681641398981917762647796462066086184627106541702 (-9865236607675911/2000000000000000:ℚ) true)
private def leaf_adv350B4Span17_25_14 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 3872234807992860090821057479666506404262071299988538740043353336420671460739468092664918982509824874987441494167341555155324629309247653371206568524907120103598510437017457499999922717493313221266934764917091718054164785759340518896223299056075272 (-12709002770333169/2500000000000000:ℚ) true)
private def leaf_adv350B4Span17_25_15 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 3312423297237109198406582228206955459010161174377515462324608727001622401012089498412078419411144539290397687099883395385879720669030000200888267605775136611270484128832791214806839745087090973396587854260523850268846619901808176188275027213508740 (-494482476571874403/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_25_16 : ReplayLeaf 102 14 := (decodeReplayLeaf 16 2819693131694178089280782108648608015061344392853371322373251271119317198059842253098701854207361381627474556519564671661846737139770940741710096283458907813962669374094466470843381255552273644542673668290322806698652354868929933907989368301322764 (-619011464315993967/125000000000000000:ℚ) true)

private def tree_adv350B4Span17_25 : ChartTree 102 14 :=
  .split 2 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 0 false
            (.split 0 true
              (.split 2 true
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_adv350B4Span17_25_0)
                    (.leaf leaf_adv350B4Span17_25_1))
                  (.leaf leaf_adv350B4Span17_25_2))
                (.leaf leaf_adv350B4Span17_25_3))
              (.leaf leaf_adv350B4Span17_25_4))
            (.leaf leaf_adv350B4Span17_25_5))
          (.leaf leaf_adv350B4Span17_25_6))
        (.leaf leaf_adv350B4Span17_25_7))
      (.split 1 false
        (.leaf leaf_adv350B4Span17_25_8)
        (.split 2 true
          (.leaf leaf_adv350B4Span17_25_9)
          (.leaf leaf_adv350B4Span17_25_10))))
    (.split 1 false
      (.split 2 true
        (.leaf leaf_adv350B4Span17_25_11)
        (.split 1 true
          (.leaf leaf_adv350B4Span17_25_12)
          (.leaf leaf_adv350B4Span17_25_13)))
      (.split 2 true
        (.leaf leaf_adv350B4Span17_25_14)
        (.split 1 true
          (.leaf leaf_adv350B4Span17_25_15)
          (.leaf leaf_adv350B4Span17_25_16))))

private theorem support_adv350B4Span17_25 : ∀ j, ((model_adv350B4Span17_25.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_25_0_valid : leaf_adv350B4Span17_25_0.Valid model_adv350B4Span17_25 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv350B4Span17_25_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_25_1_valid : leaf_adv350B4Span17_25_1.Valid model_adv350B4Span17_25 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B4Span17_25_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_25_2_valid : leaf_adv350B4Span17_25_2.Valid model_adv350B4Span17_25 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B4Span17_25_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_25_3_valid : leaf_adv350B4Span17_25_3.Valid model_adv350B4Span17_25 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true true) leaf_adv350B4Span17_25_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_25_4_valid : leaf_adv350B4Span17_25_4.Valid model_adv350B4Span17_25 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv350B4Span17_25_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_25_5_valid : leaf_adv350B4Span17_25_5.Valid model_adv350B4Span17_25 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B4Span17_25_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_25_6_valid : leaf_adv350B4Span17_25_6.Valid model_adv350B4Span17_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B4Span17_25_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_25_7_valid : leaf_adv350B4Span17_25_7.Valid model_adv350B4Span17_25 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B4Span17_25_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_25_8_valid : leaf_adv350B4Span17_25_8.Valid model_adv350B4Span17_25 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false false) leaf_adv350B4Span17_25_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_25_9_valid : leaf_adv350B4Span17_25_9.Valid model_adv350B4Span17_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false) leaf_adv350B4Span17_25_9 (by decide +kernel)
private theorem leaf_adv350B4Span17_25_10_valid : leaf_adv350B4Span17_25_10.Valid model_adv350B4Span17_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_adv350B4Span17_25_10 (by decide +kernel)
private theorem leaf_adv350B4Span17_25_11_valid : leaf_adv350B4Span17_25_11.Valid model_adv350B4Span17_25 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) leaf_adv350B4Span17_25_11 (by decide +kernel)
private theorem leaf_adv350B4Span17_25_12_valid : leaf_adv350B4Span17_25_12.Valid model_adv350B4Span17_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv350B4Span17_25_12 (by decide +kernel)
private theorem leaf_adv350B4Span17_25_13_valid : leaf_adv350B4Span17_25_13.Valid model_adv350B4Span17_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv350B4Span17_25_13 (by decide +kernel)
private theorem leaf_adv350B4Span17_25_14_valid : leaf_adv350B4Span17_25_14.Valid model_adv350B4Span17_25 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv350B4Span17_25_14 (by decide +kernel)
private theorem leaf_adv350B4Span17_25_15_valid : leaf_adv350B4Span17_25_15.Valid model_adv350B4Span17_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B4Span17_25_15 (by decide +kernel)
private theorem leaf_adv350B4Span17_25_16_valid : leaf_adv350B4Span17_25_16.Valid model_adv350B4Span17_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B4Span17_25_16 (by decide +kernel)

private theorem valid_adv350B4Span17_25 : tree_adv350B4Span17_25.Valid model_adv350B4Span17_25 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B4Span17_25_0_valid,leaf_adv350B4Span17_25_1_valid⟩,leaf_adv350B4Span17_25_2_valid⟩,leaf_adv350B4Span17_25_3_valid⟩,leaf_adv350B4Span17_25_4_valid⟩,leaf_adv350B4Span17_25_5_valid⟩,leaf_adv350B4Span17_25_6_valid⟩,leaf_adv350B4Span17_25_7_valid⟩,⟨leaf_adv350B4Span17_25_8_valid,⟨leaf_adv350B4Span17_25_9_valid,leaf_adv350B4Span17_25_10_valid⟩⟩⟩,⟨⟨leaf_adv350B4Span17_25_11_valid,⟨leaf_adv350B4Span17_25_12_valid,leaf_adv350B4Span17_25_13_valid⟩⟩,⟨leaf_adv350B4Span17_25_14_valid,⟨leaf_adv350B4Span17_25_15_valid,leaf_adv350B4Span17_25_16_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span17_25 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_25.orders model_adv350B4Span17_25.signs := by
    simpa only [model_adv350B4Span17_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_25.orders model_adv350B4Span17_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_25.orders model_adv350B4Span17_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_25.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_22_1_valid
    · exact cap_adv350B4Span17_25_1_valid
    · exact cap_adv350B4Span17_25_2_valid
    · exact cap_adv350B4Span17_25_3_valid
    · exact cap_adv350B4Span17_25_4_valid
    · exact cap_adv350B4Span17_25_5_valid
    · exact cap_adv350B4Span17_25_6_valid
    · exact cap_adv350B4Span17_23_4_valid
    · exact cap_adv350B4Span17_22_4_valid
    · exact cap_adv350B4Span17_22_3_valid
    · exact cap_adv350B4Span17_23_3_valid
    · exact cap_adv350B4Span17_22_2_valid
    · exact cap_adv350B4Span17_23_7_valid
    · exact cap_adv350B4Span17_22_0_valid
  have hExtra : model_adv350B4Span17_25.extra.eval (chartPoint p X)≤model_adv350B4Span17_25.extra.bound := by
    simp only [model_adv350B4Span17_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_25.signs i (model_adv350B4Span17_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_25 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_25 valid_adv350B4Span17_25
private def model_adv350B4Span17_26 : ChartReplay 64 33 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 117235239265431206352972694778255825332388987314579052640562810717578688531591730352245000788066741091621776030678574263063756920723694576173195412785461334506079992680506969926269283220264740033577346251007436735873700043759244717863040021464371999538297776995207270836331979680979141841847959313672908704503753813344516534171815248761438654732616810470033671753304672334067745771184418776489180313009378141671529923277527827315512982834115080178393585054413690844562042409039872467046613217650287543278826149672845515311101092606624722004565126193094673920412170690245074220166736958959368510684486231437473075780956805603309472943601420200597510229282980169667244743225750784851036549244177283432191788367997581129117012739942217221139719887392152048392771223420926031963940967439922591299484772237167352773659558592793933336383416178926072720607055253 j.val
  caps := ![cap_adv350B4Span17_22_1,cap_adv350B4Span17_23_4,cap_adv350B4Span17_22_4,cap_adv350B4Span17_22_0,cap_adv350B4Span17_22_2,cap_adv350B4Span17_22_3,cap_adv350B4Span17_23_3,cap_adv350B4Span17_22_5]
  extra := asRow 0 0

private def leaf_adv350B4Span17_26_0 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 4425347204279666218698639360415769688784922812064579079280085938353608018971391085622965469996557755564558463166697134997158470300243506889434015341396664811533755033075267610094208575924840237175149714206296694648177562882174252970412068534984832 (-25484848258286379/5000000000000000:ℚ) true)
private def leaf_adv350B4Span17_26_1 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 4060960766551639216591660699956710173601084902245054733671152097185702795946873437447899450586259103241779063752674382066432890701468434660927784290444967576054392374179575854759625168490474971305714388799687564495304240282458448249720822740611202 (-46772812860229251/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_26_2 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 4156601530143660432875024843900643703911823625513765496240947235846140340335429015884118641700073989048933921593466065102769630278265969078882871746054001719654857254696590161243646250078907695846981102139313614396600286979966425807766327020925056 (-2393718640143352947/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_26_3 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 4162555467952800625964825815898792500630353642096511744705007686222509963488297638559749718650092890000547336440138350306073627364290916740992543530406310268673043790886723605588008721314491386146125318282055383585597359116059013796477211875561606 (-2397147392864920521/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_26_4 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 4349523857722957192448439962029743122622118511536575879364174567540570611629687003808332676917276600033085811017773226545784774592792773780164155887260609633672400590819699879102533639494151857062304981206026023265020390851505286018298545731064067 (-500963891148253045899/100000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_26_5 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 4399838168081125463565108854361609099434091864046369625688734309094696078442938360514476134128481724373205717136944754913608510317477253056003244092231901766674487107082058222847613812329500248685739892220820151625236160603717015102970096578125954 (-2533794593356186581/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_26_6 : ReplayLeaf 33 8 := (decodeReplayLeaf 16 4235595517563203479670173766693923268892595951661779542376597154714610017285780735797727016789337820537860858805564130244305831789161895760710464804164742593113363821644959699787159788512929214587535307692890863315622919210268883231158606023262338 (-487841992911986637/100000000000000000:ℚ) true)

private def tree_adv350B4Span17_26 : ChartTree 33 8 :=
  .split 2 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 false
            (.split 0 true
              (.leaf leaf_adv350B4Span17_26_0)
              (.leaf leaf_adv350B4Span17_26_1))
            (.leaf leaf_adv350B4Span17_26_2))
          (.leaf leaf_adv350B4Span17_26_3))
        (.leaf leaf_adv350B4Span17_26_4))
      (.leaf leaf_adv350B4Span17_26_5))
    (.leaf leaf_adv350B4Span17_26_6)

private theorem support_adv350B4Span17_26 : ∀ j, ((model_adv350B4Span17_26.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_26_0_valid : leaf_adv350B4Span17_26_0.Valid model_adv350B4Span17_26 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_26) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false) leaf_adv350B4Span17_26_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_26_1_valid : leaf_adv350B4Span17_26_1.Valid model_adv350B4Span17_26 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_26) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv350B4Span17_26_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_26_2_valid : leaf_adv350B4Span17_26_2.Valid model_adv350B4Span17_26 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_26) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv350B4Span17_26_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_26_3_valid : leaf_adv350B4Span17_26_3.Valid model_adv350B4Span17_26 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_26) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B4Span17_26_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_26_4_valid : leaf_adv350B4Span17_26_4.Valid model_adv350B4Span17_26 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_26) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B4Span17_26_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_26_5_valid : leaf_adv350B4Span17_26_5.Valid model_adv350B4Span17_26 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_26) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) leaf_adv350B4Span17_26_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_26_6_valid : leaf_adv350B4Span17_26_6.Valid model_adv350B4Span17_26 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_26) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B4Span17_26_6 (by decide +kernel)

private theorem valid_adv350B4Span17_26 : tree_adv350B4Span17_26.Valid model_adv350B4Span17_26 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B4Span17_26_0_valid,leaf_adv350B4Span17_26_1_valid⟩,leaf_adv350B4Span17_26_2_valid⟩,leaf_adv350B4Span17_26_3_valid⟩,leaf_adv350B4Span17_26_4_valid⟩,leaf_adv350B4Span17_26_5_valid⟩,leaf_adv350B4Span17_26_6_valid⟩

theorem middlePrimal_replay_adv350B4Span17_26 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_26.orders model_adv350B4Span17_26.signs := by
    simpa only [model_adv350B4Span17_26,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_26.orders model_adv350B4Span17_26.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_26.orders model_adv350B4Span17_26.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_26.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_22_1_valid
    · exact cap_adv350B4Span17_23_4_valid
    · exact cap_adv350B4Span17_22_4_valid
    · exact cap_adv350B4Span17_22_0_valid
    · exact cap_adv350B4Span17_22_2_valid
    · exact cap_adv350B4Span17_22_3_valid
    · exact cap_adv350B4Span17_23_3_valid
    · exact cap_adv350B4Span17_22_5_valid
  have hExtra : model_adv350B4Span17_26.extra.eval (chartPoint p X)≤model_adv350B4Span17_26.extra.bound := by
    simp only [model_adv350B4Span17_26,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_26.signs i (model_adv350B4Span17_26.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_26 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_26,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_26 valid_adv350B4Span17_26
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (37/10 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,true,true]],![![true,true,true],![true,false,true],![false,true,true]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span17_22 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_23 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_24 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_25 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_26 p ha hb X h

#print axioms solution
