-- Prove2me | solution 1 for Hlawka320.advB0Span4p62
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:23:39.178669+00:00
-- url     : https://prove2.me/submissions/6e118fd0-f589-49f4-a3c2-57da0dde5fda

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span4N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10227267658717, 10227267658720), (10456112238340, 10456112238343), (10686520538523, 10686520538526),
  (10918479665483, 10918479665486), (11151977020449, 11151977020452), (11387000288730, 11387000288733), (11623537429321, 11623537429324),
  (11861576665044, 11861576665047), (12101106473168, 12101106473171), (12342115576493, 12342115576496), (12584592934857, 12584592934860),
  (12828527737053, 12828527737056), (13073909393121, 13073909393124), (13320727526993, 13320727526996), (13568971969483, 13568971969486),
  (13818632751585, 13818632751588), (14069700098074, 14069700098077), (14322164421383, 14322164421386), (14576016315754, 14576016315757),
  (14831246551631, 14831246551634), (15087846070298, 15087846070301), (15345805978736, 15345805978739), (15605117544699, 15605117544702),
  (15865772191983, 15865772191986), (16127761495897, 16127761495900), (16391077178904, 16391077178907), (16655711106445, 16655711106448),
  (16921655282918, 16921655282921), (17188901847814, 17188901847817), (17457443072011, 17457443072014), (17727271354189, 17727271354192),
  (17998379217400, 17998379217403), (18270759305749, 18270759305752), (18544404381207, 18544404381210), (18819307320536, 18819307320539),
  (19095461112321, 19095461112324), (19372858854117, 19372858854120), (19651493749685, 19651493749688), (19931359106336, 19931359106339),
  (20212448332355, 20212448332358), (20494754934524, 20494754934527), (20778272515721, 20778272515724), (21062994772605, 21062994772608),
  (21348915493376, 21348915493379), (21636028555603, 21636028555606), (21924327924136, 21924327924139), (22213807649073, 22213807649076),
  (22504461863799, 22504461863802), (22796284783084, 22796284783087), (23089270701245, 23089270701248), (23383413990359, 23383413990362),
  (23678709098538, 23678709098541), (23975150548250, 23975150548253), (24272732934702, 24272732934705), (24571450924255, 24571450924258),
  (24871299252905, 24871299252908), (25172272724793, 25172272724796), (25474366210772, 25474366210775), (25777574647005, 25777574647008),
  (26081893033608, 26081893033611), (26387316433338, 26387316433341), (26693839970305, 26693839970308), (27001458828732, 27001458828735),
  (27310168251745, 27310168251748)
]

def supportGridAdverse375BLower320B0Span4N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B0Span4N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span4N64 : supportGridAdverse375BLower320B0Span4N64.Valid (129/89:ℚ) (129/89:ℚ) := by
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
private def cap_adv320B0Span4p62_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p62_0_0_valid : cap_adv320B0Span4p62_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p62_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p62_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p62_0_1_valid : cap_adv320B0Span4p62_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p62_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p62_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p62_0_2_valid : cap_adv320B0Span4p62_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p62_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p62_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p62_0_3_valid : cap_adv320B0Span4p62_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p62_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p62_0 : ChartReplay 64 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 17708895480009559702258639283665028481578927969056420788822076876761120433010796752406264068804780895065621328925534763029299552072263407482048836161991985206364534949248792171879192142241723095841615633522745238632180379130478150269004546608467916797308802214219708117590345009558748629826717539064857386960211871133624248370446933941460062218722049272181196470419687948523328384934456595163980273621080536613235842485332720945803790898911 j.val
  caps := ![cap_adv320B0Span4p62_0_0,cap_adv320B0Span4p62_0_1,cap_adv320B0Span4p62_0_2,cap_adv320B0Span4p62_0_3]
  extra := asRow 0 0

private def leaf_adv320B0Span4p62_0_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3452517551157836770372297342804834446330238753545952839336681640622160876151354555786305776696425974392451474976484502430894575965301846321162617714879047355970466770782924755404704575502638041836253300009632443108144155776558970080101758756012160 (-62132756630396511/15625000000000000:ℚ) true)
private def leaf_adv320B0Span4p62_0_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3336962554086567623173772941805145144117637903550078894129682655872987263436256838934182628134211222134891777926955932388412251389133594461655726147933846948832397000953330790368413916921784610428010188845769259856951884475327168232499684064297216 (-480425492576136429/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p62_0_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3183368410054779292899362874351464012157390733437867278297029396863821325418065057081061194965804920306926664045563858030563672625365227974412061934375253018335008819614926273154357422666992259910687970876461035021178394684513746931855858050666626 (-7161131526280461/1953125000000000:ℚ) true)

private def tree_adv320B0Span4p62_0 : ChartTree 17 4 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_adv320B0Span4p62_0_0)
      (.leaf leaf_adv320B0Span4p62_0_1))
    (.leaf leaf_adv320B0Span4p62_0_2)

private theorem support_adv320B0Span4p62_0 : ∀ j, ((model_adv320B0Span4p62_0.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p62_0_0_valid : leaf_adv320B0Span4p62_0_0.Valid model_adv320B0Span4p62_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p62_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_adv320B0Span4p62_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p62_0_1_valid : leaf_adv320B0Span4p62_0_1.Valid model_adv320B0Span4p62_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p62_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span4p62_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p62_0_2_valid : leaf_adv320B0Span4p62_0_2.Valid model_adv320B0Span4p62_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p62_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B0Span4p62_0_2 (by decide +kernel)

private theorem valid_adv320B0Span4p62_0 : tree_adv320B0Span4p62_0.Valid model_adv320B0Span4p62_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span4p62_0_0_valid,leaf_adv320B0Span4p62_0_1_valid⟩,leaf_adv320B0Span4p62_0_2_valid⟩

theorem middlePrimal_replay_adv320B0Span4p62_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p62_0.orders model_adv320B0Span4p62_0.signs := by
    simpa only [model_adv320B0Span4p62_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p62_0.orders model_adv320B0Span4p62_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p62_0.orders model_adv320B0Span4p62_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p62_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p62_0_0_valid
    · exact cap_adv320B0Span4p62_0_1_valid
    · exact cap_adv320B0Span4p62_0_2_valid
    · exact cap_adv320B0Span4p62_0_3_valid
  have hExtra : model_adv320B0Span4p62_0.extra.eval (chartPoint p X)≤model_adv320B0Span4p62_0.extra.bound := by
    simp only [model_adv320B0Span4p62_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p62_0.signs i (model_adv320B0Span4p62_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p62_0 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p62_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p62_0 valid_adv320B0Span4p62_0
private def cap_adv320B0Span4p62_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p62_1_1_valid : cap_adv320B0Span4p62_1_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p62_1_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p62_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1627757/25000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p62_1_2_valid : cap_adv320B0Span4p62_1_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p62_1_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p62_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p62_1_4_valid : cap_adv320B0Span4p62_1_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p62_1_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p62_1 : ChartReplay 64 32 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 1675516115539527928910347568787829196280698638017258080515107906683629486179899647629421801678800214049739352546160308008074683401051095376745435702157252387050983236033817084028901378381696423244772420008304139374617319036458916818290379522016102829487939203310452062801864540770374896635411460615435482130770614511617854296996094015681579108470088689903022017342955430791258699723322835907997257206209298385291132461243191412663899598027559657644780648841968313765899342698732791938360440764145894411955593712712713688715519403745860695991798540982665805185271368774757705835938284061751928688175004310764860988543154183432144561756868533482849273097994707063899909794019245934338101961053964688548402929077744984898698349176194892428969565234862333767622833674656148752118737373792362705633696608168707632582308859612366120427 j.val
  caps := ![cap_adv320B0Span4p62_0_1,cap_adv320B0Span4p62_1_1,cap_adv320B0Span4p62_1_2,cap_adv320B0Span4p62_0_2,cap_adv320B0Span4p62_1_4,cap_adv320B0Span4p62_0_3]
  extra := asRow 0 0

private def leaf_adv320B0Span4p62_1_0 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 3453500458160332301840344358799903553860409202724883171004304746073410231272021738682682040096595950071905686419148274381428556260332173923077014349353475398560063127182562124872315362353703407836556219267132414839713008944777051049536782728204418 (-198881420541598531581/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p62_1_1 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 3390556225199143329153285005514703998568381061570987759770296151783352860459618734247847674625988542328474700357077024383874985616224489906998457950294469210854138555487862725776518900973669854203443614062582920780157073327014564975058889616502914 (-976282842393874803/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p62_1_2 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 3085007930075946895281896198934774617957355087609835333577553926775739672787790733098814974644117145345431021368456025401673226598020204295726749792701670976684037559557435805804590306558180221783423205173758365631634518391512831094628836803129472 (-222075678507057912927/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span4p62_1_3 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 3140531835085253174816297641655562935403739476449566017296005906086969251280992208929834149438023123807020539648476460569272243217033499714064768329286665583706176421998768883303924378727217729572517085689296104534606086825842078287892226787369088 (-904290371841798675519/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p62_1_4 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 2999188630804929256276660442267875691370345208032923068032256815779401908289850153850031234578208272569307892321223628238970160714483160743332216817713600936097508084306844639248687475002344223108844236314649458816305964561781871651784925524578432 (-863591759536424397/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p62_1_5 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 2933398796637577144668815398803597516595303317072708056148509439604070385666577311487519889589817654908734673110469658258062479844431536262870892079039654691312648695603384147141256879751534537238159735440952559483060682098100834246587283650199682 (-844648141131645051/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p62_1_6 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 3363854239543470232176760600988268415309914510946712929014737696799606526986690688322453391205860797352965118429548804637646257384303621022505673735137488157601862418057732369309860205284933803543249103777000826449857029861631298550985837335539842 (-968594224567234563/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p62_1_7 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 3361487667452287906190551467020747542853069978054087398882896716759325937388373330022138087459398637099663656262874495920983909624473355123011634206556090502747383325061686649691190011215278322944272994178639015350809355113165538610075296340291714 (-967912814227616487/250000000000000000:ℚ) true)

private def tree_adv320B0Span4p62_1 : ChartTree 32 6 :=
  .split 2 true
    (.split 2 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.split 1 false
              (.split 2 true
                (.leaf leaf_adv320B0Span4p62_1_0)
                (.leaf leaf_adv320B0Span4p62_1_1))
              (.leaf leaf_adv320B0Span4p62_1_2))
            (.leaf leaf_adv320B0Span4p62_1_3))
          (.leaf leaf_adv320B0Span4p62_1_4))
        (.leaf leaf_adv320B0Span4p62_1_5))
      (.leaf leaf_adv320B0Span4p62_1_6))
    (.leaf leaf_adv320B0Span4p62_1_7)

private theorem support_adv320B0Span4p62_1 : ∀ j, ((model_adv320B0Span4p62_1.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p62_1_0_valid : leaf_adv320B0Span4p62_1_0.Valid model_adv320B0Span4p62_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p62_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false) leaf_adv320B0Span4p62_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p62_1_1_valid : leaf_adv320B0Span4p62_1_1.Valid model_adv320B0Span4p62_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p62_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span4p62_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p62_1_2_valid : leaf_adv320B0Span4p62_1_2.Valid model_adv320B0Span4p62_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p62_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span4p62_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p62_1_3_valid : leaf_adv320B0Span4p62_1_3.Valid model_adv320B0Span4p62_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p62_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span4p62_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p62_1_4_valid : leaf_adv320B0Span4p62_1_4.Valid model_adv320B0Span4p62_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p62_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span4p62_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p62_1_5_valid : leaf_adv320B0Span4p62_1_5.Valid model_adv320B0Span4p62_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p62_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_adv320B0Span4p62_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p62_1_6_valid : leaf_adv320B0Span4p62_1_6.Valid model_adv320B0Span4p62_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p62_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span4p62_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p62_1_7_valid : leaf_adv320B0Span4p62_1_7.Valid model_adv320B0Span4p62_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p62_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B0Span4p62_1_7 (by decide +kernel)

private theorem valid_adv320B0Span4p62_1 : tree_adv320B0Span4p62_1.Valid model_adv320B0Span4p62_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p62_1_0_valid,leaf_adv320B0Span4p62_1_1_valid⟩,leaf_adv320B0Span4p62_1_2_valid⟩,leaf_adv320B0Span4p62_1_3_valid⟩,leaf_adv320B0Span4p62_1_4_valid⟩,leaf_adv320B0Span4p62_1_5_valid⟩,leaf_adv320B0Span4p62_1_6_valid⟩,leaf_adv320B0Span4p62_1_7_valid⟩

theorem middlePrimal_replay_adv320B0Span4p62_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p62_1.orders model_adv320B0Span4p62_1.signs := by
    simpa only [model_adv320B0Span4p62_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p62_1.orders model_adv320B0Span4p62_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p62_1.orders model_adv320B0Span4p62_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p62_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p62_0_1_valid
    · exact cap_adv320B0Span4p62_1_1_valid
    · exact cap_adv320B0Span4p62_1_2_valid
    · exact cap_adv320B0Span4p62_0_2_valid
    · exact cap_adv320B0Span4p62_1_4_valid
    · exact cap_adv320B0Span4p62_0_3_valid
  have hExtra : model_adv320B0Span4p62_1.extra.eval (chartPoint p X)≤model_adv320B0Span4p62_1.extra.bound := by
    simp only [model_adv320B0Span4p62_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p62_1.signs i (model_adv320B0Span4p62_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p62_1 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p62_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p62_1 valid_adv320B0Span4p62_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(129/40 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![true,true,false]],![![true,true,true],![false,false,true],![true,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span4p62_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span4p62_1 p ha hb X h

#print axioms solution
