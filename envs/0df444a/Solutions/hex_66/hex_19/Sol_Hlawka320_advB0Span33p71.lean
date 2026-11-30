-- Prove2me | solution 1 for Hlawka320.advB0Span33p71
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T20:38:51.415008+00:00
-- url     : https://prove2.me/submissions/5950bb64-f8a4-42ff-8316-5cf210f739e4

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span33N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113042854953, 10113042854956), (10226475851839, 10226475851842), (10340297320500, 10340297320503),
  (10454505610640, 10454505610643), (10569099091449, 10569099091452), (10684076151220, 10684076151223), (10799435196991, 10799435196994),
  (10915174654182, 10915174654185), (11031292966255, 11031292966258), (11147788594375, 11147788594378), (11264660017081, 11264660017084),
  (11381905729965, 11381905729968), (11499524245365, 11499524245368), (11617514092054, 11617514092057), (11735873814949, 11735873814952),
  (11854601974822, 11854601974825), (11973697148015, 11973697148018), (12093157926166, 12093157926169), (12212982915943, 12212982915946),
  (12333170738780, 12333170738783), (12453720030625, 12453720030628), (12574629441684, 12574629441687), (12695897636186, 12695897636189),
  (12817523292139, 12817523292142), (12939505101102, 12939505101105), (13061841767953, 13061841767956), (13184532010676, 13184532010679),
  (13307574560137, 13307574560140), (13430968159876, 13430968159879), (13554711565900, 13554711565903), (13678803546482, 13678803546485),
  (13803242881960, 13803242881963), (13928028364549, 13928028364552), (14053158798148, 14053158798151), (14178632998160, 14178632998163),
  (14304449791305, 14304449791308), (14430608015449, 14430608015452), (14557106519430, 14557106519433), (14683944162886, 14683944162889),
  (14811119816092, 14811119816095), (14938632359799, 14938632359802), (15066480685071, 15066480685074), (15194663693135, 15194663693138),
  (15323180295226, 15323180295229), (15452029412438, 15452029412441), (15581209975580, 15581209975583), (15710720925030, 15710720925033),
  (15840561210599, 15840561210602), (15970729791391, 15970729791394), (16101225635668, 16101225635671), (16232047720723, 16232047720726),
  (16363195032746, 16363195032749), (16494666566698, 16494666566701), (16626461326191, 16626461326194), (16758578323362, 16758578323365),
  (16891016578756, 16891016578759), (17023775121209, 17023775121212), (17156852987731, 17156852987734), (17290249223398, 17290249223401),
  (17423962881236, 17423962881239), (17557993022120, 17557993022123), (17692338714660, 17692338714663), (17826999035102, 17826999035105),
  (17961973067225, 17961973067228), (18097259902237, 18097259902240), (18232858638681, 18232858638684), (18368768382339, 18368768382342),
  (18504988246130, 18504988246133), (18641517350025, 18641517350028), (18778354820949, 18778354820952), (18915499792697, 18915499792700),
  (19052951405840, 19052951405843), (19190708807643, 19190708807646), (19328771151976, 19328771151979), (19467137599233, 19467137599236),
  (19605807316250, 19605807316253), (19744779476221, 19744779476224), (19884053258622, 19884053258625), (20023627849131, 20023627849134),
  (20163502439554, 20163502439557), (20303676227744, 20303676227747), (20444148417536, 20444148417539), (20584918218663, 20584918218666),
  (20725984846694, 20725984846697), (20867347522960, 20867347522963), (21009005474483, 21009005474486), (21150957933909, 21150957933912),
  (21293204139446, 21293204139449), (21435743334788, 21435743334791), (21578574769061, 21578574769064), (21721697696751, 21721697696754),
  (21865111377648, 21865111377651), (22008815076778, 22008815076781), (22152808064349, 22152808064352), (22297089615684, 22297089615687),
  (22441659011168, 22441659011171), (22586515536189, 22586515536192), (22731658481081, 22731658481084), (22877087141064, 22877087141067),
  (23022800816196, 23022800816199), (23168798811314, 23168798811317), (23315080435982, 23315080435985), (23461645004436, 23461645004439),
  (23608491835537, 23608491835540), (23755620252718, 23755620252721), (23903029583930, 23903029583933), (24050719161599, 24050719161602),
  (24198688322572, 24198688322575), (24346936408073, 24346936408076), (24495462763653, 24495462763656), (24644266739144, 24644266739147),
  (24793347688615, 24793347688618), (24942704970325, 24942704970328), (25092337946677, 25092337946680), (25242245984180, 25242245984183),
  (25392428453399, 25392428453402), (25542884728918, 25542884728921), (25693614189292, 25693614189295), (25844616217012, 25844616217015),
  (25995890198462, 25995890198465), (26147435523876, 26147435523879), (26299251587302, 26299251587305), (26451337786561, 26451337786564),
  (26603693523212, 26603693523215), (26756318202507, 26756318202510), (26909211233362, 26909211233365), (27062372028313, 27062372028316),
  (27215800003486, 27215800003489)
]

def supportGridAdverse375BLower320B0Span33N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower320B0Span33N128[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span33N128 : supportGridAdverse375BLower320B0Span33N128.Valid (13/9:ℚ) (13/9:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (129/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2397743141239/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1660937809217/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12397743141239/10000000000000 : ℝ) ^ (129/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12397743141239/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(129/40:ℚ)) ⟨12397743141239, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (1757335118807/1250000000000 : ℝ) ^ (129/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1757335118807/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(129/40:ℚ)) ⟨1757335118807, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (129/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2519243/2150000:ℚ),(6154277/2687500:ℚ),(709413/1000000:ℚ),(2397743141239/10000000000000:ℚ),(1660937809217/10000000000000:ℚ)⟩
private def cap_adv320B0Span33p71_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(3200791/50000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p71_0_0_valid : cap_adv320B0Span33p71_0_0.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p71_0_0) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p71_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(23977431/100000000:ℚ),(23977431/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p71_0_1_valid : cap_adv320B0Span33p71_0_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p71_0_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p71_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8242415064533/10000000000000:ℚ),(41553281/100000000:ℚ),(5987939/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p71_0_2_valid : cap_adv320B0Span33p71_0_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p71_0_2) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p71_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8242415062647/10000000000000:ℚ),(22795529/100000000:ℚ),(41553281/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p71_0_3_valid : cap_adv320B0Span33p71_0_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p71_0_3) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p71_0 : ChartReplay 128 13 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 1120889414330346288677245588520416020904388758479646818761596201288954690681858432184326159112090255095590674102956525006315783964950064538228267332108400404967007665571390146116773670636049167249824932228881734632466534471811063557948088876972981754015074444707055510562728271500367289510031173585409474156799499553443662695220832158536 j.val
  caps := ![cap_adv320B0Span33p71_0_0,cap_adv320B0Span33p71_0_1,cap_adv320B0Span33p71_0_2,cap_adv320B0Span33p71_0_3]
  extra := asRow 0 0

private def leaf_adv320B0Span33p71_0_0 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 3499084776014832924550957225479709973296452724065768609853922146719655036121657027578522299281956080966092313394194571301780723551025015700690286466661157563899152562630642842798733257794769333643352149963194153593493425428344071086931872243986566 (-43323908347820119710033/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p71_0_1 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 3419053365365418511193375249794302264149807136957652580169468232507412560520184141145734786875936452371277926577188964007051677452554557002037685703296973968841018283673418494309784283157180641242990575375488645587335156057825052174516741337743490 (-16933199723867822648799/4300000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p71_0_2 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 3313973454311165217278566578080803930588305178140506599398588138081857811906850006133304802472124757895458291906272984958782638502593705121394544387190239433627976487023263941051869968640597002372629049301428043625512989597726002916008191745376388 (-82063906209690004941651/21500000000000000000000:ℚ) true)

private def tree_adv320B0Span33p71_0 : ChartTree 13 4 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_adv320B0Span33p71_0_0)
      (.leaf leaf_adv320B0Span33p71_0_1))
    (.leaf leaf_adv320B0Span33p71_0_2)

private theorem support_adv320B0Span33p71_0 : ∀ j, ((model_adv320B0Span33p71_0.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p71_0_0_valid : leaf_adv320B0Span33p71_0_0.Valid model_adv320B0Span33p71_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p71_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_adv320B0Span33p71_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p71_0_1_valid : leaf_adv320B0Span33p71_0_1.Valid model_adv320B0Span33p71_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p71_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span33p71_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p71_0_2_valid : leaf_adv320B0Span33p71_0_2.Valid model_adv320B0Span33p71_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p71_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B0Span33p71_0_2 (by decide +kernel)

private theorem valid_adv320B0Span33p71_0 : tree_adv320B0Span33p71_0.Valid model_adv320B0Span33p71_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span33p71_0_0_valid,leaf_adv320B0Span33p71_0_1_valid⟩,leaf_adv320B0Span33p71_0_2_valid⟩

theorem middlePrimal_replay_adv320B0Span33p71_0 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p71_0.orders model_adv320B0Span33p71_0.signs := by
    simpa only [model_adv320B0Span33p71_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p71_0.orders model_adv320B0Span33p71_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p71_0.orders model_adv320B0Span33p71_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p71_0.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p71_0_0_valid
    · exact cap_adv320B0Span33p71_0_1_valid
    · exact cap_adv320B0Span33p71_0_2_valid
    · exact cap_adv320B0Span33p71_0_3_valid
  have hExtra : model_adv320B0Span33p71_0.extra.eval (chartPoint p X)≤model_adv320B0Span33p71_0.extra.bound := by
    simp only [model_adv320B0Span33p71_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p71_0.signs i (model_adv320B0Span33p71_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p71_0 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p71_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p71_0 valid_adv320B0Span33p71_0
private def cap_adv320B0Span33p71_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(706563/50000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p71_1_1_valid : cap_adv320B0Span33p71_1_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p71_1_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p71_1_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9750577186457/10000000000000:ℚ),(11390039/100000000:ℚ),(1588499/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p71_1_2_valid : cap_adv320B0Span33p71_1_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p71_1_2) (p:=(129/40:ℚ)) (caps:=![⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p71_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(23977431/100000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p71_1_4_valid : cap_adv320B0Span33p71_1_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p71_1_4) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p71_1 : ChartReplay 128 31 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 8227562577105160786805930250985743835668895663420987733444346098371110457723478721406173116038934460158494359415189779455329246895431362314623629190591825149838210526573511936725976117470902335692983922995434225712511803137747793193683205076383308565630540863245225970082154822295546555475122127130960536595182485805466443164497115049613488958422829520134963280001907439086064180058824442373483403423714135684037281797669679477424360242407062784544264981594270962015755174783348790157929760251503101382923729269407673057772552638156826656950631597111849165043975382354664148320913538590649975867112318551329201613931402834214682471973699669715015508131507818299518649019966331263788625995644810783071106959769537888306501743465273379871672379545002205333608910165961488346809476754596119909675322224104 j.val
  caps := ![cap_adv320B0Span33p71_0_0,cap_adv320B0Span33p71_1_1,cap_adv320B0Span33p71_1_2,cap_adv320B0Span33p71_0_2,cap_adv320B0Span33p71_1_4,cap_adv320B0Span33p71_0_3,cap_adv320B0Span33p71_0_1]
  extra := asRow 0 0

private def leaf_adv320B0Span33p71_1_0 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 3496866541197851371389886189406738485722172698179795598480084421971753298959330685847295329819928688153669521576613708714903092505183842231857161660441368946672504398623893405610880469669422977656160210950862628755409926779538461288214158785982592 (-86592885793592911991853/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p71_1_1 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 3462046456345598122731908827099813443571685390666699925185718505970351880135860056941540070444230987276924254838611508921201385315447203152086886498862699089023814818494807562160055312044168339290926251758682121563387729661666125830050856353149056 (-42865318071393369661941/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p71_1_2 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 3145269172823568967935069427793736391219356009910309096177401522978714312393927489520261163777601431174894517582231568447958316505960946539837969826900596348852348482189745940695264762285497128526211747741161729874465130581005426896841305372106880 (-38943141757907352038631/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p71_1_3 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 3137209731316452710701805793833222034071150135585823492928509712100149499927364995042455309959936515907854557439594176682568797170659773915468433430760400962281116772012622780612579363678718813780141617292947374826150640013502201562836002336755840 (-1553734140460725897/430000000000000000:ℚ) true)
private def leaf_adv320B0Span33p71_1_4 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 3069322676375303695974006629081781853815666738785163185182107464242268563707749882778829430392803587666107969467435898125198337880972510739151073698352707201554069670013776218272863705531353687960850476616816609501467930074852191669300982333382786 (-76005620777942235988059/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p71_1_5 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 2982607518946455795689170440050287117220980023547249495868264888301568987757805594521173726539518343455501824588542884791052719973371891236670929994344201036145083877215398933442892093165882924376336228389260903696181932950687268095830659937894530 (-36929146627355127535257/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p71_1_6 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 3397102600462485936282902539329313386377600141197237170716034623668310877580679293872246588130683593418280885714981113079004418672385157854760105306694040272151486930251198791304604979756173184175832581300279841381553243166643458344948573584617734 (-42061216690117388192043/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p71_1_7 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 3443765938496269372651428178132066208513756769349458508995375135430501188491325974232705632678746788242678219647368715134349076758541635452158667392424600839735536174610161632632016631184660419665927809997471612237214214556689121011970069425860738 (-85277958468525873338283/21500000000000000000000:ℚ) true)

private def tree_adv320B0Span33p71_1 : ChartTree 31 7 :=
  .split 2 true
    (.split 2 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.split 1 false
              (.split 2 false
                (.leaf leaf_adv320B0Span33p71_1_0)
                (.leaf leaf_adv320B0Span33p71_1_1))
              (.leaf leaf_adv320B0Span33p71_1_2))
            (.leaf leaf_adv320B0Span33p71_1_3))
          (.leaf leaf_adv320B0Span33p71_1_4))
        (.leaf leaf_adv320B0Span33p71_1_5))
      (.leaf leaf_adv320B0Span33p71_1_6))
    (.leaf leaf_adv320B0Span33p71_1_7)

private theorem support_adv320B0Span33p71_1 : ∀ j, ((model_adv320B0Span33p71_1.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p71_1_0_valid : leaf_adv320B0Span33p71_1_0.Valid model_adv320B0Span33p71_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p71_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_adv320B0Span33p71_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p71_1_1_valid : leaf_adv320B0Span33p71_1_1.Valid model_adv320B0Span33p71_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p71_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv320B0Span33p71_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p71_1_2_valid : leaf_adv320B0Span33p71_1_2.Valid model_adv320B0Span33p71_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p71_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span33p71_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p71_1_3_valid : leaf_adv320B0Span33p71_1_3.Valid model_adv320B0Span33p71_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p71_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span33p71_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p71_1_4_valid : leaf_adv320B0Span33p71_1_4.Valid model_adv320B0Span33p71_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p71_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span33p71_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p71_1_5_valid : leaf_adv320B0Span33p71_1_5.Valid model_adv320B0Span33p71_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p71_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_adv320B0Span33p71_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span33p71_1_6_valid : leaf_adv320B0Span33p71_1_6.Valid model_adv320B0Span33p71_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p71_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span33p71_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span33p71_1_7_valid : leaf_adv320B0Span33p71_1_7.Valid model_adv320B0Span33p71_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p71_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B0Span33p71_1_7 (by decide +kernel)

private theorem valid_adv320B0Span33p71_1 : tree_adv320B0Span33p71_1.Valid model_adv320B0Span33p71_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span33p71_1_0_valid,leaf_adv320B0Span33p71_1_1_valid⟩,leaf_adv320B0Span33p71_1_2_valid⟩,leaf_adv320B0Span33p71_1_3_valid⟩,leaf_adv320B0Span33p71_1_4_valid⟩,leaf_adv320B0Span33p71_1_5_valid⟩,leaf_adv320B0Span33p71_1_6_valid⟩,leaf_adv320B0Span33p71_1_7_valid⟩

theorem middlePrimal_replay_adv320B0Span33p71_1 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p71_1.orders model_adv320B0Span33p71_1.signs := by
    simpa only [model_adv320B0Span33p71_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p71_1.orders model_adv320B0Span33p71_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p71_1.orders model_adv320B0Span33p71_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p71_1.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p71_0_0_valid
    · exact cap_adv320B0Span33p71_1_1_valid
    · exact cap_adv320B0Span33p71_1_2_valid
    · exact cap_adv320B0Span33p71_0_2_valid
    · exact cap_adv320B0Span33p71_1_4_valid
    · exact cap_adv320B0Span33p71_0_3_valid
    · exact cap_adv320B0Span33p71_0_1_valid
  have hExtra : model_adv320B0Span33p71_1.extra.eval (chartPoint p X)≤model_adv320B0Span33p71_1.extra.bound := by
    simp only [model_adv320B0Span33p71_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p71_1.signs i (model_adv320B0Span33p71_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p71_1 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p71_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p71_1 valid_adv320B0Span33p71_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (129/40 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![true,true,false]],![![true,true,true],![false,false,true],![true,false,false]]]
    OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span33p71_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span33p71_1 p ha hb X h

#print axioms solution
