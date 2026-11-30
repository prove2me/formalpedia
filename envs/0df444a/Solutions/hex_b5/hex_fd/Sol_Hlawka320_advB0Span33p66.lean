-- Prove2me | solution 1 for Hlawka320.advB0Span33p66
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T20:48:10.19287+00:00
-- url     : https://prove2.me/submissions/c483bb64-c586-4e03-a83c-956ee11d9753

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
private def cap_adv320B0Span33p66_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(3200791/50000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_0_0_valid : cap_adv320B0Span33p66_0_0.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_0_0) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p66_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(23977431/100000000:ℚ),(23977431/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_0_1_valid : cap_adv320B0Span33p66_0_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_0_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p66_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8242415064533/10000000000000:ℚ),(41553281/100000000:ℚ),(5987939/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_0_2_valid : cap_adv320B0Span33p66_0_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_0_2) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p66_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8242415062647/10000000000000:ℚ),(22795529/100000000:ℚ),(41553281/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_0_3_valid : cap_adv320B0Span33p66_0_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_0_3) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p66_0 : ChartReplay 128 22 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 49439683636651210453858826634154815133325440759822392016621622285978895218746420854639708625268202734035261419027502963749156596226727055808260535522519533039663611770004485068815647149419101061133325556535827965295588809596825441997788837012184756286284289835171770051402778635910910965171090110788074271962332044930367760660493308314313222626818131030141194421018107164936197766508759062340991496180118622763342402204449894640606169504432069298978888292618963034131993948318315850897155314040425950728955588656520929969771488610101860891072291545269943810009314149536 j.val
  caps := ![cap_adv320B0Span33p66_0_0,cap_adv320B0Span33p66_0_1,cap_adv320B0Span33p66_0_2,cap_adv320B0Span33p66_0_3]
  extra := asRow 0 0

private def leaf_adv320B0Span33p66_0_0 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 3498197122640386988254702843041614749828167072669355068162035592385268110603004056192675564325783222388813974087399247399384559619678206650291001292706886825139538601468389228219841986641282001152257446605767020093673850227001762441155285707747456 (-17325167162544905192433/4300000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_0_1 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 3129066158220984227633741600807228685039019095643498225272309992652323339814485258826928839874695108117420203547045243738438686394139919471294925705355468813189594326703599104472844900722904646368197995882115758557673677511974960945124561805729920 (-77485048365138119208099/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_0_2 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 3089357975991596878456646869161520781968984674164287623908630461529997513270567868323553110262675394148826691932564288160000378490312541987897371242188808823802564227814020224083194631810624927613987374392239587542837336599784968181043184422875266 (-4634471727731376178139/1343750000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_0_3 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 3372501586338728365415466792527884270371337430191812610773660918816158488611486614230819706070206250884914080920911405116126642298307618760408651790605436781361731402813181432598327506571838163523335345308442944180123233331959056271125496207696000 (-83513236806994675009533/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_0_4 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 3243999779697289473734417035399679786825964413434259941931839105272543122660387312541453802771946873422620668166632866079533271875176195331307591692197887821896355768157822536999556676857519996171885129515057119009031337518601896890194408892199042 (-80331147980238158408349/21500000000000000000000:ℚ) true)

private def tree_adv320B0Span33p66_0 : ChartTree 22 4 :=
  .split 1 true
    (.split 1 false
      (.split 0 true
        (.split 0 false
          (.leaf leaf_adv320B0Span33p66_0_0)
          (.leaf leaf_adv320B0Span33p66_0_1))
        (.leaf leaf_adv320B0Span33p66_0_2))
      (.leaf leaf_adv320B0Span33p66_0_3))
    (.leaf leaf_adv320B0Span33p66_0_4)

private theorem support_adv320B0Span33p66_0 : ∀ j, ((model_adv320B0Span33p66_0.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p66_0_0_valid : leaf_adv320B0Span33p66_0_0.Valid model_adv320B0Span33p66_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span33p66_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_0_1_valid : leaf_adv320B0Span33p66_0_1.Valid model_adv320B0Span33p66_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span33p66_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_0_2_valid : leaf_adv320B0Span33p66_0_2.Valid model_adv320B0Span33p66_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span33p66_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_0_3_valid : leaf_adv320B0Span33p66_0_3.Valid model_adv320B0Span33p66_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span33p66_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_0_4_valid : leaf_adv320B0Span33p66_0_4.Valid model_adv320B0Span33p66_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span33p66_0_4 (by decide +kernel)

private theorem valid_adv320B0Span33p66_0 : tree_adv320B0Span33p66_0.Valid model_adv320B0Span33p66_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span33p66_0_0_valid,leaf_adv320B0Span33p66_0_1_valid⟩,leaf_adv320B0Span33p66_0_2_valid⟩,leaf_adv320B0Span33p66_0_3_valid⟩,leaf_adv320B0Span33p66_0_4_valid⟩

theorem middlePrimal_replay_adv320B0Span33p66_0 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p66_0.orders model_adv320B0Span33p66_0.signs := by
    simpa only [model_adv320B0Span33p66_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p66_0.orders model_adv320B0Span33p66_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p66_0.orders model_adv320B0Span33p66_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p66_0.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p66_0_0_valid
    · exact cap_adv320B0Span33p66_0_1_valid
    · exact cap_adv320B0Span33p66_0_2_valid
    · exact cap_adv320B0Span33p66_0_3_valid
  have hExtra : model_adv320B0Span33p66_0.extra.eval (chartPoint p X)≤model_adv320B0Span33p66_0.extra.bound := by
    simp only [model_adv320B0Span33p66_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p66_0.signs i (model_adv320B0Span33p66_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p66_0 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p66_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p66_0 valid_adv320B0Span33p66_0
private def cap_adv320B0Span33p66_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_1_1_valid : cap_adv320B0Span33p66_1_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_1_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p66_1_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1950115433653/2000000000000:ℚ),(11390039/100000000:ℚ),(1402143/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_1_2_valid : cap_adv320B0Span33p66_1_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_1_2) (p:=(129/40:ℚ)) (caps:=![⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p66_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(3200791/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_1_3_valid : cap_adv320B0Span33p66_1_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_1_3) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p66_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1950115433653/2000000000000:ℚ),(1402143/100000000:ℚ),(11390039/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_1_4_valid : cap_adv320B0Span33p66_1_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_1_4) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p66_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9750577186457/10000000000000:ℚ),(1588499/25000000:ℚ),(11390039/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_1_5_valid : cap_adv320B0Span33p66_1_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_1_5) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p66_1_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(706563/50000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_1_6_valid : cap_adv320B0Span33p66_1_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_1_6) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p66_1_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9750577186457/10000000000000:ℚ),(11390039/100000000:ℚ),(1588499/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_1_7_valid : cap_adv320B0Span33p66_1_7.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_1_7) (p:=(129/40:ℚ)) (caps:=![⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p66_1_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(23977431/100000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_1_11_valid : cap_adv320B0Span33p66_1_11.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_1_11) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p66_1 : ChartReplay 128 48 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 2474967309210872843410882959174587210900303792670572920364402561946838578396338645733955066097212375142229604929822266934887524258577582338107801938491636045209528368875094283532127111041641349696227047364700343653108624982349511950141104783171663847801559137279048920383548680989656987208868171412274256781315491752042233602453619429734858647097643246040963746489059990230154024796227585074915482033027268400076650221705521612093918266692227011705198642773354069331018772694624088068516547270985197485391442016547020951604560268704964765924542674407177511867668505076703523389780973018727855902317420289534133891370328006831052209198659871282062121898362112081750675613829567809159113970733355434366343572701398854828574474529935760677774558537377152480679469587717826313889873090553467800600759473576828471436331254307585327943870238796058070365124288835006047942249438339354532756056969274155307981559710503106931220978773731578824756051736840043807826700513865333174190550707204572018072136518273120190796775543782037197279541703819464966436319567560667592357412066773630623609815551281207135637207474116848493145263086354480080537406348660030163335307513211822802060090983915328700145539867299146450549312113033237648410490994102850363192 j.val
  caps := ![cap_adv320B0Span33p66_0_0,cap_adv320B0Span33p66_1_1,cap_adv320B0Span33p66_1_2,cap_adv320B0Span33p66_1_3,cap_adv320B0Span33p66_1_4,cap_adv320B0Span33p66_1_5,cap_adv320B0Span33p66_1_6,cap_adv320B0Span33p66_1_7,cap_adv320B0Span33p66_0_2,cap_adv320B0Span33p66_0_3,cap_adv320B0Span33p66_0_1,cap_adv320B0Span33p66_1_11]
  extra := asRow 0 0

private def leaf_adv320B0Span33p66_1_0 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3498824723451950939100215905383221801306360187628859711905646049813435756439806579199984299280970793577520527773622778303064347293201295623497786412044070259050487700580416057711857183118011194412672612220441795361560629605771272680298961469436034 (-43320688069161978515031/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_1_1 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3462429242049135587415580572946509952208908784537372101432160144433348497925813138847509718888734283999792807646996179582823285259061121532423501876214096118937474593469619019787014685484227858496367004198264791162923339682208037307853661603782784 (-85740115047580449492003/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_1_2 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3435887992006998544482018674795328602085921960187368758886479165916856153619356586348425791450406439583236638460235608170487421908917841828681528320917456546845842558681239375463484482089255411417429770271496320027068497996521950762307481877532802 (-10635359375761673995749/2687500000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_1_3 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3400917225656721167915670743882329511171502102130587688531340971168552560369652705770151414036462122449091335740247519052947125161859250470016558866874463003836433884166052571223493216858794298389067012901297921348372566540664684818891869285249154 (-84216895264694131220589/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_1_4 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3476403134217421346945355775419708496598563256831607980373858378396324925202904835539410074380491405330156462634758446441744385612186881616192436857411544736994863924847407879209911454314656665856945295457203108439460871546822269366467855943557250 (-86086151471246618053371/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_1_5 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3121047610396132292739635117607000920999854216255848457793022680397414013860200206066288592030430184874132199761082691696941499451096852069464722368083692674754268262455363461485608739408721379296357538428203272253742102156075721984027583706914944 (-96608105175213939/26875000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_1_6 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 2957490254642778347860972991388205859202041346927732655334401027967414526633056388434155673556233558604381958593118019170664887904996901869718903333276945681436825551595830993229199865523357884653326199648979276747846771387300320581050409282662530 (-73236315340227961438059/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_1_7 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3406673154693521591518474713163152452105524916821055276994061814470384508630635620524210809802516398892518930671900244669724189419608736718920616357424759800963967689786685290465360692690908052778670659877339651123399167723394465547111721709547650 (-84359427916461960261717/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_1_8 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3443271333316324537664083780700902977043582983149057159269415729742832509958560170948647632118947930701370191167059636035758115880351173049002650954047811510902560767894422481756234748407841386261683177040668330210063946828478591163205782185484422 (-21316427037075807728013/5375000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_1_9 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3390953440902664762875033996780972373955493071869794797159951884012371704069496944466676482327414812291705472045900001531022883514881734870330055512795207803021077245702327827665245281921696794519560285796893425952639828650662418262319011855483014 (-134352259526260419747/34400000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_1_10 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3487896264547362416700449016897821329956903864730077059886711429391397823182957453021682386971388472396513559392887686472397045969891340282648089942547761590954234406085616620862288451920116462358438344998005409406549684541444242714928709778448518 (-21592688767551963722589/5375000000000000000000:ℚ) true)

private def tree_adv320B0Span33p66_1 : ChartTree 48 12 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 2 true
                    (.split 1 false
                      (.leaf leaf_adv320B0Span33p66_1_0)
                      (.leaf leaf_adv320B0Span33p66_1_1))
                    (.leaf leaf_adv320B0Span33p66_1_2))
                  (.leaf leaf_adv320B0Span33p66_1_3))
                (.leaf leaf_adv320B0Span33p66_1_4))
              (.leaf leaf_adv320B0Span33p66_1_5))
            (.leaf leaf_adv320B0Span33p66_1_6))
          (.leaf leaf_adv320B0Span33p66_1_7))
        (.leaf leaf_adv320B0Span33p66_1_8))
      (.leaf leaf_adv320B0Span33p66_1_9))
    (.leaf leaf_adv320B0Span33p66_1_10)

private theorem support_adv320B0Span33p66_1 : ∀ j, ((model_adv320B0Span33p66_1.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p66_1_0_valid : leaf_adv320B0Span33p66_1_0.Valid model_adv320B0Span33p66_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_adv320B0Span33p66_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_1_1_valid : leaf_adv320B0Span33p66_1_1.Valid model_adv320B0Span33p66_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B0Span33p66_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_1_2_valid : leaf_adv320B0Span33p66_1_2.Valid model_adv320B0Span33p66_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span33p66_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_1_3_valid : leaf_adv320B0Span33p66_1_3.Valid model_adv320B0Span33p66_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span33p66_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_1_4_valid : leaf_adv320B0Span33p66_1_4.Valid model_adv320B0Span33p66_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span33p66_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_1_5_valid : leaf_adv320B0Span33p66_1_5.Valid model_adv320B0Span33p66_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span33p66_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_1_6_valid : leaf_adv320B0Span33p66_1_6.Valid model_adv320B0Span33p66_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span33p66_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_1_7_valid : leaf_adv320B0Span33p66_1_7.Valid model_adv320B0Span33p66_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span33p66_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_1_8_valid : leaf_adv320B0Span33p66_1_8.Valid model_adv320B0Span33p66_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span33p66_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_1_9_valid : leaf_adv320B0Span33p66_1_9.Valid model_adv320B0Span33p66_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span33p66_1_9 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_1_10_valid : leaf_adv320B0Span33p66_1_10.Valid model_adv320B0Span33p66_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B0Span33p66_1_10 (by decide +kernel)

private theorem valid_adv320B0Span33p66_1 : tree_adv320B0Span33p66_1.Valid model_adv320B0Span33p66_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span33p66_1_0_valid,leaf_adv320B0Span33p66_1_1_valid⟩,leaf_adv320B0Span33p66_1_2_valid⟩,leaf_adv320B0Span33p66_1_3_valid⟩,leaf_adv320B0Span33p66_1_4_valid⟩,leaf_adv320B0Span33p66_1_5_valid⟩,leaf_adv320B0Span33p66_1_6_valid⟩,leaf_adv320B0Span33p66_1_7_valid⟩,leaf_adv320B0Span33p66_1_8_valid⟩,leaf_adv320B0Span33p66_1_9_valid⟩,leaf_adv320B0Span33p66_1_10_valid⟩

theorem middlePrimal_replay_adv320B0Span33p66_1 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p66_1.orders model_adv320B0Span33p66_1.signs := by
    simpa only [model_adv320B0Span33p66_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p66_1.orders model_adv320B0Span33p66_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p66_1.orders model_adv320B0Span33p66_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p66_1.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p66_0_0_valid
    · exact cap_adv320B0Span33p66_1_1_valid
    · exact cap_adv320B0Span33p66_1_2_valid
    · exact cap_adv320B0Span33p66_1_3_valid
    · exact cap_adv320B0Span33p66_1_4_valid
    · exact cap_adv320B0Span33p66_1_5_valid
    · exact cap_adv320B0Span33p66_1_6_valid
    · exact cap_adv320B0Span33p66_1_7_valid
    · exact cap_adv320B0Span33p66_0_2_valid
    · exact cap_adv320B0Span33p66_0_3_valid
    · exact cap_adv320B0Span33p66_0_1_valid
    · exact cap_adv320B0Span33p66_1_11_valid
  have hExtra : model_adv320B0Span33p66_1.extra.eval (chartPoint p X)≤model_adv320B0Span33p66_1.extra.bound := by
    simp only [model_adv320B0Span33p66_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p66_1.signs i (model_adv320B0Span33p66_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p66_1 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p66_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p66_1 valid_adv320B0Span33p66_1
private def cap_adv320B0Span33p66_2_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8242415064533/10000000000000:ℚ),(5987939/100000000:ℚ),(41553281/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_2_5_valid : cap_adv320B0Span33p66_2_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_2_5) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p66_2_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8242415062647/10000000000000:ℚ),(41553281/100000000:ℚ),(22795529/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_2_6_valid : cap_adv320B0Span33p66_2_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_2_6) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p66_2 : ChartReplay 128 39 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 7058491226034398709707733494967738195171152319554970037494629506536385540389554669986938670288843076545160681766557398369852350965470808949240607626214932620877715275401951268724784725679335622953776357599483144492804329579869312384001378401676091400299732208190518600284141041591522031246993873173563251219280507798630434786644330216598048685755356713265794687376216301031175143769753595470099272205462553063478465629230516095389594824961938599090225634658808223296436718752230087539746545542155862240006915811202106757233890494762000306954588079368262363506899591752113602065003753515611731132641514294226807747523531856556329455587567712274783300722481394654731251434539452946712153922412103945404702431263544159538053904153752107872058356321786210541863810223630821130069870299011194254908549963277894625986687160539134607819281714755719311189458877373874883345321297557205164357454216851571151654649136542017048863548934925041520922778604589154953109422761455438585128658426923653595192860259128900669844 j.val
  caps := ![cap_adv320B0Span33p66_0_0,cap_adv320B0Span33p66_1_1,cap_adv320B0Span33p66_1_3,cap_adv320B0Span33p66_1_2,cap_adv320B0Span33p66_1_5,cap_adv320B0Span33p66_2_5,cap_adv320B0Span33p66_2_6,cap_adv320B0Span33p66_0_2,cap_adv320B0Span33p66_1_11,cap_adv320B0Span33p66_0_1,cap_adv320B0Span33p66_0_3]
  extra := asRow 0 0

private def leaf_adv320B0Span33p66_2_0 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3499007390581707680299544820566281663680029179807098973800808566724760305199920244820485214271762755378547018172778812149879631544301598300149640048286845689457410487633671644664134981464781166175722335387329482020789413913557461344832380403732736 (-86645900891698344168363/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_2_1 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3456986996206924396413531713881106604254581942017999190647519704328493034777992461940746341297681343139402223538333061750016318283338816895161002102992403590516762917969660815231381189484082396243306589689222700357626725512373494897278491278954752 (-3424214000958996264579/860000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_2_2 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3356811566049642501460834608188895969585327689062562573466987064212523989479097975312996711407250613196601169772853245365455278610234476433678051627325272813753422657414087875532963024615055102263734612044580624806521528991408240620307719813927042 (-83124705879088360611717/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_2_3 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3388726376175945142378137810339375266595340530211383242966594791314066776168586254753373603275724979985773326266392037029760426331457270678046042979262435258806418701241097706805031491791481467110820661662632072083589085602448770790656646188163202 (-1678300282246526817/430000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_2_4 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 2888546840352644037943366869992170878575842688760729820144555930958164265408509369236375106570336336753317265210672380916522176635539902466133003449851233429295406396376916798387549712688675095565620803302823759333918182899504682539656386259939458 (-71529070289428776145521/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_2_5 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3110727790137064736944452590658255346490327074159338792816617804130881152224622220136861950457845006559966825551877843519653103957648524696597753426717650075865404148431200846915228290057495722601605423607708341154332484576355062069198145582661760 (-77030935136468336814177/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_2_6 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3376786488879000977414675253897194296171166943604345607323244199560522398066277582004778555030288670331624043172675525809937227089206314296734077213746163615365787388424203687718853136250481767567134295892481941167496239638897251044803813721501830 (-41809672246065756541059/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_2_7 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3452675473702783268508545505559794810553128488406302131729976572831446124813539690490323289863615110681137076917587451741158917821903756351153944393346125786236292425372509754938699854651253508371688192594397687206815583483415352878394373497839750 (-17099717167866633609933/4300000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_2_8 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3300086637034476938210335975533196746088641284954926943552763398244672991687462890792933784329708949432350188209336223227104421693346450658939118382890122253288989686219723221388709645879309312220068901689920648247875234232706929515535349727719554 (-81720026558694278911941/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_2_9 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3333747138548693557659247166954332896524271799019215527778956038236630228693810177627526293648497349650537005080530529133459724111768808287463848256417827338117258502027356796654388034457292119918429855052610831039789944247622366836182167521996928 (-10319195245253029762107/2687500000000000000000:ℚ) true)

private def tree_adv320B0Span33p66_2 : ChartTree 39 11 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 0 true
              (.split 2 true
                (.split 1 true
                  (.split 1 false
                    (.leaf leaf_adv320B0Span33p66_2_0)
                    (.leaf leaf_adv320B0Span33p66_2_1))
                  (.leaf leaf_adv320B0Span33p66_2_2))
                (.leaf leaf_adv320B0Span33p66_2_3))
              (.leaf leaf_adv320B0Span33p66_2_4))
            (.leaf leaf_adv320B0Span33p66_2_5))
          (.leaf leaf_adv320B0Span33p66_2_6))
        (.leaf leaf_adv320B0Span33p66_2_7))
      (.leaf leaf_adv320B0Span33p66_2_8))
    (.leaf leaf_adv320B0Span33p66_2_9)

private theorem support_adv320B0Span33p66_2 : ∀ j, ((model_adv320B0Span33p66_2.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p66_2_0_valid : leaf_adv320B0Span33p66_2_0.Valid model_adv320B0Span33p66_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false false) leaf_adv320B0Span33p66_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_2_1_valid : leaf_adv320B0Span33p66_2_1.Valid model_adv320B0Span33p66_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span33p66_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_2_2_valid : leaf_adv320B0Span33p66_2_2.Valid model_adv320B0Span33p66_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span33p66_2_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_2_3_valid : leaf_adv320B0Span33p66_2_3.Valid model_adv320B0Span33p66_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B0Span33p66_2_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_2_4_valid : leaf_adv320B0Span33p66_2_4.Valid model_adv320B0Span33p66_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv320B0Span33p66_2_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_2_5_valid : leaf_adv320B0Span33p66_2_5.Valid model_adv320B0Span33p66_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span33p66_2_5 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_2_6_valid : leaf_adv320B0Span33p66_2_6.Valid model_adv320B0Span33p66_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span33p66_2_6 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_2_7_valid : leaf_adv320B0Span33p66_2_7.Valid model_adv320B0Span33p66_2 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span33p66_2_7 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_2_8_valid : leaf_adv320B0Span33p66_2_8.Valid model_adv320B0Span33p66_2 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span33p66_2_8 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_2_9_valid : leaf_adv320B0Span33p66_2_9.Valid model_adv320B0Span33p66_2 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_2) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B0Span33p66_2_9 (by decide +kernel)

private theorem valid_adv320B0Span33p66_2 : tree_adv320B0Span33p66_2.Valid model_adv320B0Span33p66_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span33p66_2_0_valid,leaf_adv320B0Span33p66_2_1_valid⟩,leaf_adv320B0Span33p66_2_2_valid⟩,leaf_adv320B0Span33p66_2_3_valid⟩,leaf_adv320B0Span33p66_2_4_valid⟩,leaf_adv320B0Span33p66_2_5_valid⟩,leaf_adv320B0Span33p66_2_6_valid⟩,leaf_adv320B0Span33p66_2_7_valid⟩,leaf_adv320B0Span33p66_2_8_valid⟩,leaf_adv320B0Span33p66_2_9_valid⟩

theorem middlePrimal_replay_adv320B0Span33p66_2 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p66_2.orders model_adv320B0Span33p66_2.signs := by
    simpa only [model_adv320B0Span33p66_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p66_2.orders model_adv320B0Span33p66_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p66_2.orders model_adv320B0Span33p66_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p66_2.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p66_0_0_valid
    · exact cap_adv320B0Span33p66_1_1_valid
    · exact cap_adv320B0Span33p66_1_3_valid
    · exact cap_adv320B0Span33p66_1_2_valid
    · exact cap_adv320B0Span33p66_1_5_valid
    · exact cap_adv320B0Span33p66_2_5_valid
    · exact cap_adv320B0Span33p66_2_6_valid
    · exact cap_adv320B0Span33p66_0_2_valid
    · exact cap_adv320B0Span33p66_1_11_valid
    · exact cap_adv320B0Span33p66_0_1_valid
    · exact cap_adv320B0Span33p66_0_3_valid
  have hExtra : model_adv320B0Span33p66_2.extra.eval (chartPoint p X)≤model_adv320B0Span33p66_2.extra.bound := by
    simp only [model_adv320B0Span33p66_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p66_2.signs i (model_adv320B0Span33p66_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p66_2 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p66_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p66_2 valid_adv320B0Span33p66_2
private def cap_adv320B0Span33p66_3_11 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(3200791/50000000:ℚ),(23977431/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_3_11_valid : cap_adv320B0Span33p66_3_11.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_3_11) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p66_3_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6659164164533/10000000000000:ℚ),(39603119/100000000:ℚ),(39603119/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_3_13_valid : cap_adv320B0Span33p66_3_13.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_3_13) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p66_3_15 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7187690964533/10000000000000:ℚ),(29032583/100000000:ℚ),(39603119/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_3_15_valid : cap_adv320B0Span33p66_3_15.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_3_15) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3954326948381/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(3954326948381/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p66_3_16 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727059738377/1250000000000:ℚ),(10034731/20000000:ℚ),(8828943/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_3_16_valid : cap_adv320B0Span33p66_3_16.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_3_16) (p:=(129/40:ℚ)) (caps:=![⟨(3954326948381/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(3954326948381/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p66_3_17 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7187690964533/10000000000000:ℚ),(39603119/100000000:ℚ),(29032583/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_3_17_valid : cap_adv320B0Span33p66_3_17.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_3_17) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(3954326948381/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3954326948381/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p66_3_18 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(727059738377/1250000000000:ℚ),(8828943/25000000:ℚ),(10034731/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p66_3_18_valid : cap_adv320B0Span33p66_3_18.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p66_3_18) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(3954326948381/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3954326948381/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p66_3 : ChartReplay 128 132 19 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 895065449181443268304511082431660015795740359621814228265579334368069389900909298960377013828474309435740248058339994398826822446666462331971270228250697428603086941770779429275206342305921665071543173923664178276820061531696752058090926994914480591025622154810274082043888896096276219730721067242388277294729848833052587169852057587714246825348398314494768385033395124010521038682233324514618291867714182517168973229067007426820503384639318902074790960337004479598105483331765645393200305869605633013338309126472561988424331684804361701226261090001521278588412668146999781143476907429654034939559592306000789851338589382638126337527273701658130641066654098191799884104268623815752408858509173464498700897565038942564785552706424063915948377867747598615949058214068783843367880575879043723127912737766640404721468893516425905564866861023632408971312853208026497711032321352541408368893867344570834159257644229003929498159179935331087051114208174089193595407995891259135697173111366894824801113255202027791698964389653965322640715252858616395674205685460650118704377945664449635258624328250650935145500748284372943446876053641435095465276804989764334958680559085905137763492210579856720004537054039718781288467686115849395400704557616072469724073981469936468990506448780613260701667522032101662322978242100693129807707636095297300471008602877101374144687780365136712187169102999196220385746603478649894020797544456109326618709678976153893915230695573115230429129198751683224324522226278472890483635823775834873873592685270986442594519713730092556504020971393242427400124399187479635902565724053642255372290718265788673452393418632539239324948585634574225495409712108514351993822449723923519574160285637249086870766326732830071165701908166534026266929719943355332005149351932410141707006782130872076401476663459241718556484534335924767661691477850236366391972340470999825282060520992822384307090607389805083724255593195883598409661225624745428562922419074505601447022026760011598638686496962067134485053864072579512035225116655933322260601805435912877713818286077276948128139066291264779286068840100295809652388191777116195447873122423823812411903292535359458960586177156915595671673130877154011750614868750555194564113294456903698727135337703874603004670249310187856874590325824587591162375989177587611945576717250104396690114144843478542676072499455057468430412773844685393377837139436372622304114858750333184803106474120902504734845023125049335490564424091595048492845325585597875777123693436240537140227508582576607822580875155851996184152393647123828135491973785237552415181942718798480129110794033059393381059838607312830337135821454203071509015528697509417911609015424192197900485153570614539382392713928004536406392270291609214138660641514282357900407576596049246935810927575242255668049663958185016502591986956556006429075449497528845433263772575691563089085834201257548900995047603830274706995071569740261459374872552873911103130622749128148262672357116807724241137565615894744634229374259733707619311563728814817197768560155435099906752481946468348328840612715297116915520167836873822500003253272560020407464304157443267657621006153380153908190240646444987036975656016090287867031171308481576654198704099901077624242747509825847116260172821089252055462793420854476614304819955131498386900902640437358558802796565218389592228686181715924598382117986511271376627289964444978343107271642886194733781224776174784 j.val
  caps := ![cap_adv320B0Span33p66_1_6,cap_adv320B0Span33p66_0_0,cap_adv320B0Span33p66_1_1,cap_adv320B0Span33p66_1_2,cap_adv320B0Span33p66_1_7,cap_adv320B0Span33p66_1_3,cap_adv320B0Span33p66_1_5,cap_adv320B0Span33p66_0_2,cap_adv320B0Span33p66_1_11,cap_adv320B0Span33p66_2_5,cap_adv320B0Span33p66_0_3,cap_adv320B0Span33p66_3_11,cap_adv320B0Span33p66_0_1,cap_adv320B0Span33p66_3_13,cap_adv320B0Span33p66_2_6,cap_adv320B0Span33p66_3_15,cap_adv320B0Span33p66_3_16,cap_adv320B0Span33p66_3_17,cap_adv320B0Span33p66_3_18]
  extra := asRow 0 0

private def leaf_adv320B0Span33p66_3_0 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3498738950906921169098541252857937422351402526667277150777575502127966219974739157766781453602233764083049891757772027101085503089165615757480464689058120098129606929271692164860848137322080978769613375572058274300193532913638039607713755521405184 (-10829906655674574819243/2687500000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_1 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3474189092956391612280121092969270475330091038228993701867673292306321554176979433246598204526464620013570552853387219807141932936740107727954753984459587386756209680880504042767952493901887395899667360920715728680627336256210532422692861518336256 (-86031324180834520738059/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_2 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3423966858500646471815835389360436208237316871472643784093282322051062075510051057968376841736911778994405959612598647244676885534515367239125529175307011431290311427421563718472700044220128463584004390771398125101186151433161476656793149319086208 (-8478767331426241744143/2150000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_3 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3433940619229420849914534202334464293827181924853028350674789269122320113959252770207509858564487619821612412138048246735425956982471824197410961047467458085049278500365228266417212053716624553569123348866297524603073653482334861470023277119590657 (-5314665700645012350957/1343750000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_4 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3214450708160363648700505707806262853503307038133750922496066233749216521533079502823329824621426568863010019833552352298144584906862781988507410783350979052580336135514689224511906585011960473616149800643004494936418658040845356851579004846432384 (-79599423878017483870401/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_5 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3393115466441731726296224465975678875871095529429663356195402833380597608176740089239781096969738357204764430904203654719577477584923895598935459282359664538994143377536254582034221827626569113433153637825632262953446501147534121045289348944417032 (-84023698560314201920401/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_6 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3427252288190065655776598570246030350993445120874504529523767576861066763406206129467847610902342298715803788356746404704051970075080197675930499629022683572407935759367980127617487968521181463227531878458297836990039269595428980245520371051450632 (-339476120484071661/86000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_7 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3496810748670838395403449342317641473562916499090250303689500023902144910857735570214807610125903271524857330557229695343725850824029976253554656770168291510087109241539442910229502317084932489059795257870333282789187560707789003930059224001073416 (-86591506176806175411717/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_8 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3392532041225786304571773515775389047215212658836420540270580280027230605607211458639637879946680591727479580780445162394106643553835353977355910320280934331081995297077480728661827460340119776206331258983234218888532587718688283799036456673243266 (-42004625546393966911941/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_9 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3349999564180103238495190276971060259807859097431778498920530882226209088495282698534722439274474934335573078919043163936574327544176819958293013606931979848277868066223692625242729861443562631944293640484491154785209279873359352071057853665583234 (-16591204517329275829779/4300000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_10 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3483357873270915041546722765879196246418488986501889760070263781086566381350916416043846947138996857116900511907896543688090906731867849110076421779095346952646254851979693095319028658020830433647510608937082377883160711209597151503938330244960513 (-17251674207808679669109/4300000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_11 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3331743973244103713330748945810148064933468488310769461407959378337891781134491014723978937305650621070380397035812008141254738050155652934075513496362439391905183956502584112873085082945924860909993297691606923425947629146553944125371957368483969 (-5156497228237909358079/1343750000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_12 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3450488573344249732343930636287598256818878073337257940327124833376021266312973337490491992541932874137669633263197326803579122330229197938357967602506349278010696366376850852250442961874245493994362150674292292231796667601607972240664338676109569 (-85444428628897409899971/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_13 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3494162583204524344588616201654337902918440265499755248604454128006657839333240453643317671917094267214405400912714223307486739901037766253282328711545030274439324435492570973430719747668330017576735417796724245878769340145366939512198497758925057 (-86525927715208413863721/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_14 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3448343712732961171337635487856644818767032360195279106190523129620765246081658394528819686538519832335911471143459588463228268183975764559793724355915582059619345915094027067624190030242802985219860409451143604692016388133152276204676482307940481 (-85391317761124224970401/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_15 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3481598064446193533617276051991749911253265653583544378085360528930467067119803547365654696545045718376222695865572065498127885706364591134068110062276008698496140606122870773283434309212504459568080762815138832686594774605546975698291838626398336 (-43107395904322419104361/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_16 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3448400286667914931704020295181230319484114857191485567361259068725074038470035672921347175493622898922837611119950920342237515045365378774507997851553304367959242883710760452595107858443463881096937972052423142237375350868226508403951146690990349 (-43107729902497215620643/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_17 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 2819868714058600859488018921324147431007173700413311542014354282132566114304742968692796187322487050697147093076301980207760036897989077178439266477324728332154612064672128683589318062737760266509766200809065579435216875306872187827731778418037005 (-83599378833838587620401/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_18 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 2763025037083280209302747877789225670037775381501487999194758913086408166612208616614904382972521824485115511572510857247243611574088777232834616239565306698730292366365024612742241063534494555275848061092281265252595769307649682259664972524343565 (-21592576849264249875377/5375000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_19 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3318023127014159268660575814775367451560929932943685628596324389215316711372932240293676187550024310652019534605299786278364954492537687427121398388203158665694954165147647869180291500442780086968316338976922605830908357891083538827721752535806221 (-42869784495931979204331/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_20 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 2601781664666654215761913310184615194777891670752430960253843348087732709058531287223405221955930819031039911585688119096641851386491012587375283346037166587221334133248105846434787178287707683150790785166069347275581250942858635064446985669234961 (-42973936998879149708173/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_21 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 1433061115196327538640396420716916666692521770346238622109892973425677021492560359058509162789784879098586754040323928097270042783249009938267985968275539435222218271792557632070167047075180737440498747103520873126108630558658463817609795402518802 (-21416188271408382842657/5375000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_22 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 3114677051919594348439682618486279343212543740594573842314999929227411317543671502446628060815317814286871816806322694370490326374149332178275259326736900975273390063398334113987928157089801141404356199998803612334021082483464850292901574528520461 (-4181209899021120925423/1075000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_23 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 2293073928861116242672448831526854577925055251692356799941768060475470490533492809310089698257684085273080183953576305334993049990631511300691839070574000986263477226879656464791701843622447936057574743279239632885248757571937885368891107907522829 (-41441259018725704515037/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_3_24 : ReplayLeaf 132 19 := (decodeReplayLeaf 16 2582614431132409605031457748359659155553651603959273535130009189577104327743338056657549773400881484593074402384161900198207655208744954311249249149406142015351886050104924725749968515290847142924464598204638685998897200080894316181617604962865421 (-10828966087095035302229/2687500000000000000000:ℚ) true)

private def tree_adv320B0Span33p66_3 : ChartTree 132 19 :=
  .split 2 false
    (.split 0 true
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.split 2 true
                (.split 0 false
                  (.split 2 false
                    (.leaf leaf_adv320B0Span33p66_3_0)
                    (.leaf leaf_adv320B0Span33p66_3_1))
                  (.leaf leaf_adv320B0Span33p66_3_2))
                (.leaf leaf_adv320B0Span33p66_3_3))
              (.leaf leaf_adv320B0Span33p66_3_4))
            (.leaf leaf_adv320B0Span33p66_3_5))
          (.leaf leaf_adv320B0Span33p66_3_6))
        (.leaf leaf_adv320B0Span33p66_3_7))
      (.split 2 true
        (.leaf leaf_adv320B0Span33p66_3_8)
        (.leaf leaf_adv320B0Span33p66_3_9)))
    (.split 0 false
      (.split 2 true
        (.split 0 true
          (.leaf leaf_adv320B0Span33p66_3_10)
          (.leaf leaf_adv320B0Span33p66_3_11))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv320B0Span33p66_3_12)
            (.leaf leaf_adv320B0Span33p66_3_13))
          (.leaf leaf_adv320B0Span33p66_3_14)))
      (.split 0 true
        (.leaf leaf_adv320B0Span33p66_3_15)
        (.split 2 true
          (.leaf leaf_adv320B0Span33p66_3_16)
          (.split 1 true
            (.split 1 false
              (.split 2 false
                (.leaf leaf_adv320B0Span33p66_3_17)
                (.leaf leaf_adv320B0Span33p66_3_18))
              (.split 2 false
                (.leaf leaf_adv320B0Span33p66_3_19)
                (.split 0 true
                  (.leaf leaf_adv320B0Span33p66_3_20)
                  (.leaf leaf_adv320B0Span33p66_3_21))))
            (.split 2 false
              (.leaf leaf_adv320B0Span33p66_3_22)
              (.split 1 false
                (.leaf leaf_adv320B0Span33p66_3_23)
                (.leaf leaf_adv320B0Span33p66_3_24)))))))

private def supportIndex_adv320B0Span33p66_3 {n : ℕ} (start : ℕ) (h : start+n≤132)
    (j : Fin n) : Fin 132 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv320B0Span33p66_3_through64 : ∀ j : Fin 64, ((model_adv320B0Span33p66_3.support (supportIndex_adv320B0Span33p66_3 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span33p66_3_through128 : ∀ j : Fin 64, ((model_adv320B0Span33p66_3.support (supportIndex_adv320B0Span33p66_3 64 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span33p66_3_through132 : ∀ j : Fin 4, ((model_adv320B0Span33p66_3.support (supportIndex_adv320B0Span33p66_3 128 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span33p66_3 : ∀ j, ((model_adv320B0Span33p66_3.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv320B0Span33p66_3 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv320B0Span33p66_3_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv320B0Span33p66_3 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv320B0Span33p66_3_through128 a
    rwa [hEq] at hValid
  by_cases ht132 : j.val<132
  · let a : Fin 4 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv320B0Span33p66_3 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv320B0Span33p66_3_through132 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv320B0Span33p66_3_0_valid : leaf_adv320B0Span33p66_3_0.Valid model_adv320B0Span33p66_3 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_adv320B0Span33p66_3_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_1_valid : leaf_adv320B0Span33p66_3_1.Valid model_adv320B0Span33p66_3 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span33p66_3_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_2_valid : leaf_adv320B0Span33p66_3_2.Valid model_adv320B0Span33p66_3 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span33p66_3_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_3_valid : leaf_adv320B0Span33p66_3_3.Valid model_adv320B0Span33p66_3 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv320B0Span33p66_3_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_4_valid : leaf_adv320B0Span33p66_3_4.Valid model_adv320B0Span33p66_3 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span33p66_3_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_5_valid : leaf_adv320B0Span33p66_3_5.Valid model_adv320B0Span33p66_3 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B0Span33p66_3_5 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_6_valid : leaf_adv320B0Span33p66_3_6.Valid model_adv320B0Span33p66_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span33p66_3_6 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_7_valid : leaf_adv320B0Span33p66_3_7.Valid model_adv320B0Span33p66_3 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span33p66_3_7 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_8_valid : leaf_adv320B0Span33p66_3_8.Valid model_adv320B0Span33p66_3 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_adv320B0Span33p66_3_8 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_9_valid : leaf_adv320B0Span33p66_3_9.Valid model_adv320B0Span33p66_3 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_adv320B0Span33p66_3_9 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_10_valid : leaf_adv320B0Span33p66_3_10.Valid model_adv320B0Span33p66_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false) leaf_adv320B0Span33p66_3_10 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_11_valid : leaf_adv320B0Span33p66_3_11.Valid model_adv320B0Span33p66_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B0Span33p66_3_11 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_12_valid : leaf_adv320B0Span33p66_3_12.Valid model_adv320B0Span33p66_3 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false false) leaf_adv320B0Span33p66_3_12 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_13_valid : leaf_adv320B0Span33p66_3_13.Valid model_adv320B0Span33p66_3 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span33p66_3_13 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_14_valid : leaf_adv320B0Span33p66_3_14.Valid model_adv320B0Span33p66_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_adv320B0Span33p66_3_14 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_15_valid : leaf_adv320B0Span33p66_3_15.Valid model_adv320B0Span33p66_3 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_adv320B0Span33p66_3_15 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_16_valid : leaf_adv320B0Span33p66_3_16.Valid model_adv320B0Span33p66_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_adv320B0Span33p66_3_16 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_17_valid : leaf_adv320B0Span33p66_3_17.Valid model_adv320B0Span33p66_3 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 2 false false) leaf_adv320B0Span33p66_3_17 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_18_valid : leaf_adv320B0Span33p66_3_18.Valid model_adv320B0Span33p66_3 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B0Span33p66_3_18 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_19_valid : leaf_adv320B0Span33p66_3_19.Valid model_adv320B0Span33p66_3 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_adv320B0Span33p66_3_19 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_20_valid : leaf_adv320B0Span33p66_3_20.Valid model_adv320B0Span33p66_3 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_adv320B0Span33p66_3_20 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_21_valid : leaf_adv320B0Span33p66_3_21.Valid model_adv320B0Span33p66_3 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_adv320B0Span33p66_3_21 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_22_valid : leaf_adv320B0Span33p66_3_22.Valid model_adv320B0Span33p66_3 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 2 false false) leaf_adv320B0Span33p66_3_22 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_23_valid : leaf_adv320B0Span33p66_3_23.Valid model_adv320B0Span33p66_3 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span33p66_3_23 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_3_24_valid : leaf_adv320B0Span33p66_3_24.Valid model_adv320B0Span33p66_3 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 2 false true).bisect 1 false true) leaf_adv320B0Span33p66_3_24 (by decide +kernel)

private theorem valid_adv320B0Span33p66_3 : tree_adv320B0Span33p66_3.Valid model_adv320B0Span33p66_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span33p66_3_0_valid,leaf_adv320B0Span33p66_3_1_valid⟩,leaf_adv320B0Span33p66_3_2_valid⟩,leaf_adv320B0Span33p66_3_3_valid⟩,leaf_adv320B0Span33p66_3_4_valid⟩,leaf_adv320B0Span33p66_3_5_valid⟩,leaf_adv320B0Span33p66_3_6_valid⟩,leaf_adv320B0Span33p66_3_7_valid⟩,⟨leaf_adv320B0Span33p66_3_8_valid,leaf_adv320B0Span33p66_3_9_valid⟩⟩,⟨⟨⟨leaf_adv320B0Span33p66_3_10_valid,leaf_adv320B0Span33p66_3_11_valid⟩,⟨⟨leaf_adv320B0Span33p66_3_12_valid,leaf_adv320B0Span33p66_3_13_valid⟩,leaf_adv320B0Span33p66_3_14_valid⟩⟩,⟨leaf_adv320B0Span33p66_3_15_valid,⟨leaf_adv320B0Span33p66_3_16_valid,⟨⟨⟨leaf_adv320B0Span33p66_3_17_valid,leaf_adv320B0Span33p66_3_18_valid⟩,⟨leaf_adv320B0Span33p66_3_19_valid,⟨leaf_adv320B0Span33p66_3_20_valid,leaf_adv320B0Span33p66_3_21_valid⟩⟩⟩,⟨leaf_adv320B0Span33p66_3_22_valid,⟨leaf_adv320B0Span33p66_3_23_valid,leaf_adv320B0Span33p66_3_24_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span33p66_3 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p66_3.orders model_adv320B0Span33p66_3.signs := by
    simpa only [model_adv320B0Span33p66_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p66_3.orders model_adv320B0Span33p66_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p66_3.orders model_adv320B0Span33p66_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p66_3.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p66_1_6_valid
    · exact cap_adv320B0Span33p66_0_0_valid
    · exact cap_adv320B0Span33p66_1_1_valid
    · exact cap_adv320B0Span33p66_1_2_valid
    · exact cap_adv320B0Span33p66_1_7_valid
    · exact cap_adv320B0Span33p66_1_3_valid
    · exact cap_adv320B0Span33p66_1_5_valid
    · exact cap_adv320B0Span33p66_0_2_valid
    · exact cap_adv320B0Span33p66_1_11_valid
    · exact cap_adv320B0Span33p66_2_5_valid
    · exact cap_adv320B0Span33p66_0_3_valid
    · exact cap_adv320B0Span33p66_3_11_valid
    · exact cap_adv320B0Span33p66_0_1_valid
    · exact cap_adv320B0Span33p66_3_13_valid
    · exact cap_adv320B0Span33p66_2_6_valid
    · exact cap_adv320B0Span33p66_3_15_valid
    · exact cap_adv320B0Span33p66_3_16_valid
    · exact cap_adv320B0Span33p66_3_17_valid
    · exact cap_adv320B0Span33p66_3_18_valid
  have hExtra : model_adv320B0Span33p66_3.extra.eval (chartPoint p X)≤model_adv320B0Span33p66_3.extra.bound := by
    simp only [model_adv320B0Span33p66_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p66_3.signs i (model_adv320B0Span33p66_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p66_3 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p66_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p66_3 valid_adv320B0Span33p66_3
private def model_adv320B0Span33p66_4 : ChartReplay 128 62 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 497817387926622213375160265119444837709856910240246238535517773174841140613660299756979226847689019670620880411570068720809501782689079495164878593277166045231725275113783176693152190174257951366181370980751127750779012243047731121419895768893484570589812030460795439524093482029287982942264064009766481013228257818165325398475544027205404458803193755092274527094297483907075741082080994288072900297296483809974713137073539247813209067006128778987370719548637998900171860223443269394201350100979105590086172527553823992515560532441736545592702459263228972115857122779990008727374790053315005868609872543743617736776285701718908198523628715696892709758953323457834789763499523267571180405594041059627497765059976310272523798857416209722417505080208539979980700795039220545912619448965769855106081746120966690626690430143735901748171272527138050363865525599273778563458845249804046990762933351106934615656976090367913506289582920937563078268329810385060673302176813913983378381348611335273488527892770579321853528355581386131100200416611739283044974868750906812190712327853606749908550341922696219225138040615643438699961958644709350481292329299563699187056600582405991452401489583122359469771017982400899117400113696667700500922281050898603245690245693448978035110043703937400333422318597082213474475216709031710713061983140433711469513037897095291551634577787175832915690080774544682777910985555001904151962814295125343813342762680399471452300563516181398012812911475896463600050493781463094147004242522986249435543315415555726493277483387661716369309904599280400193916621385374405196133497279223785976584 j.val
  caps := ![cap_adv320B0Span33p66_1_6,cap_adv320B0Span33p66_1_1,cap_adv320B0Span33p66_1_2,cap_adv320B0Span33p66_1_5,cap_adv320B0Span33p66_0_0,cap_adv320B0Span33p66_1_7,cap_adv320B0Span33p66_1_3,cap_adv320B0Span33p66_0_2,cap_adv320B0Span33p66_1_11,cap_adv320B0Span33p66_0_3]
  extra := asRow 0 0

private def leaf_adv320B0Span33p66_4_0 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 3498662659444913716627460015526411864095513900035750918959627466477970896387957088806121406983836569440390730844500912676421948100734769244723793684435270702753858513631015274996393636441377722088728311291709767778688533088409209906356868332441856 (-43318682149540689792003/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_4_1 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 3464290112967604943020636276582211654737820539188522738276559915446026743241368973951779336500192447592043304486137458093769605404118494804572541817712764766880563961940794513596715392665397659755998180374651643046393885194814285657177169182158978 (-42893098470302973513399/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_4_2 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 3409960147198824013589862521608300302520731160573205811572269781861664237689405571306646297205866745613263340303768848634877355512932848696553852170359252654614729433332400233475385983041339981875365150307120627061772761727293106326746973178237184 (-8444082461165454014607/2150000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_4_3 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 3482391896773814342184209435072359697965014819013641021215231848790636664892017688440998353310656138665295209699502094775103605742256928019944299371208254479124025727612364921658068684366481448974613285131510750689923606095463661526476920274080000 (-86234452105910709661941/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_4_4 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 3421721092077197518184095865065481056489573407969540405500845873011775551148456789784238745785471742255293330650625631213609615557818012680836833560783316188846167508556440729187867032178316187163201173130391910231485769639618223364029314354364544 (-2647876870647347489541/671875000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_4_5 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 3460104423188952922245019344269386230043811989834801720195626128763326461052900525798787848054085294427523602547517021481981266725454142249704282090278747715848496342538048934114343504887776164498309043054707080066818110932750280486009841045000452 (-214206368425348473/53750000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_4_6 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 3250855983209377752568114866902578745225230308211816802474510190888983017449599376050719908390347980034206118600180872205417652902218621148009455962034883969019681609963121377458140582600817711229020156994064126098146245657180305279858178809303168 (-80500929320660237020401/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_4_7 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 3415755615477456860459195819206442060752833377681850523407401372589618914474534906137761881837389680266777467070198842974326337716389247188287061735077722597265274114123793781588643456699131303420090328174515167130983605800137932529696407010218118 (-845843367041602983/215000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_4_8 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 3364466472665520018083575285400556082484387772535867354274507474473808996345249151078962186020565351192014588730062877939948498385887106366744237333949726986458864341091049846746966326831136341588474320357902650132212143461965065432722956703027464 (-83314264573074018711717/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_4_9 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 3493501798602385065049237237170112374100825446524798594354345549271092707961462908766813362716618526120120499849296534456768662459785719958966309192720457743922561277883216073890608708698262277374558074231984200000875453065910301670360769352749320 (-17301913256249244909933/4300000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_4_10 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 3495973600296335784898387156414036317005443224268203726885673948506955558148490394180776523053251531157432304413477685703520561310740018634242581576837547516433425649841415756171117191851001265226100109416655022949192867260809967700240344771616898 (-10821346922812312450449/2687500000000000000000:ℚ) true)
private def leaf_adv320B0Span33p66_4_11 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 3495749831108863424863979813328483100531028209887098776930455136933980575032964665000590043117983978684232351337255374453107285260112831184473822497492165562212387508720237644472892840241997757196225598202177623367305752298529660858812762358161542 (-10820654230779704244171/2687500000000000000000:ℚ) true)

private def tree_adv320B0Span33p66_4 : ChartTree 62 10 :=
  .split 2 true
    (.split 0 true
      (.split 2 false
        (.split 1 true
          (.split 1 false
            (.split 0 false
              (.split 2 true
                (.split 0 false
                  (.split 2 false
                    (.split 1 true
                      (.split 1 false
                        (.leaf leaf_adv320B0Span33p66_4_0)
                        (.leaf leaf_adv320B0Span33p66_4_1))
                      (.leaf leaf_adv320B0Span33p66_4_2))
                    (.leaf leaf_adv320B0Span33p66_4_3))
                  (.leaf leaf_adv320B0Span33p66_4_4))
                (.leaf leaf_adv320B0Span33p66_4_5))
              (.leaf leaf_adv320B0Span33p66_4_6))
            (.leaf leaf_adv320B0Span33p66_4_7))
          (.leaf leaf_adv320B0Span33p66_4_8))
        (.leaf leaf_adv320B0Span33p66_4_9))
      (.leaf leaf_adv320B0Span33p66_4_10))
    (.leaf leaf_adv320B0Span33p66_4_11)

private theorem support_adv320B0Span33p66_4 : ∀ j, ((model_adv320B0Span33p66_4.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p66_4_0_valid : leaf_adv320B0Span33p66_4_0.Valid model_adv320B0Span33p66_4 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_4) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false) leaf_adv320B0Span33p66_4_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_4_1_valid : leaf_adv320B0Span33p66_4_1.Valid model_adv320B0Span33p66_4 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_4) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span33p66_4_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_4_2_valid : leaf_adv320B0Span33p66_4_2.Valid model_adv320B0Span33p66_4 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_4) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span33p66_4_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_4_3_valid : leaf_adv320B0Span33p66_4_3.Valid model_adv320B0Span33p66_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span33p66_4_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_4_4_valid : leaf_adv320B0Span33p66_4_4.Valid model_adv320B0Span33p66_4 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_4) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span33p66_4_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_4_5_valid : leaf_adv320B0Span33p66_4_5.Valid model_adv320B0Span33p66_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv320B0Span33p66_4_5 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_4_6_valid : leaf_adv320B0Span33p66_4_6.Valid model_adv320B0Span33p66_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span33p66_4_6 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_4_7_valid : leaf_adv320B0Span33p66_4_7.Valid model_adv320B0Span33p66_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span33p66_4_7 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_4_8_valid : leaf_adv320B0Span33p66_4_8.Valid model_adv320B0Span33p66_4 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span33p66_4_8 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_4_9_valid : leaf_adv320B0Span33p66_4_9.Valid model_adv320B0Span33p66_4 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true) leaf_adv320B0Span33p66_4_9 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_4_10_valid : leaf_adv320B0Span33p66_4_10.Valid model_adv320B0Span33p66_4 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_4) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true) leaf_adv320B0Span33p66_4_10 (by decide +kernel)
private theorem leaf_adv320B0Span33p66_4_11_valid : leaf_adv320B0Span33p66_4_11.Valid model_adv320B0Span33p66_4 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p66_4) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B0Span33p66_4_11 (by decide +kernel)

private theorem valid_adv320B0Span33p66_4 : tree_adv320B0Span33p66_4.Valid model_adv320B0Span33p66_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span33p66_4_0_valid,leaf_adv320B0Span33p66_4_1_valid⟩,leaf_adv320B0Span33p66_4_2_valid⟩,leaf_adv320B0Span33p66_4_3_valid⟩,leaf_adv320B0Span33p66_4_4_valid⟩,leaf_adv320B0Span33p66_4_5_valid⟩,leaf_adv320B0Span33p66_4_6_valid⟩,leaf_adv320B0Span33p66_4_7_valid⟩,leaf_adv320B0Span33p66_4_8_valid⟩,leaf_adv320B0Span33p66_4_9_valid⟩,leaf_adv320B0Span33p66_4_10_valid⟩,leaf_adv320B0Span33p66_4_11_valid⟩

theorem middlePrimal_replay_adv320B0Span33p66_4 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p66_4.orders model_adv320B0Span33p66_4.signs := by
    simpa only [model_adv320B0Span33p66_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p66_4.orders model_adv320B0Span33p66_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p66_4.orders model_adv320B0Span33p66_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p66_4.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p66_1_6_valid
    · exact cap_adv320B0Span33p66_1_1_valid
    · exact cap_adv320B0Span33p66_1_2_valid
    · exact cap_adv320B0Span33p66_1_5_valid
    · exact cap_adv320B0Span33p66_0_0_valid
    · exact cap_adv320B0Span33p66_1_7_valid
    · exact cap_adv320B0Span33p66_1_3_valid
    · exact cap_adv320B0Span33p66_0_2_valid
    · exact cap_adv320B0Span33p66_1_11_valid
    · exact cap_adv320B0Span33p66_0_3_valid
  have hExtra : model_adv320B0Span33p66_4.extra.eval (chartPoint p X)≤model_adv320B0Span33p66_4.extra.bound := by
    simp only [model_adv320B0Span33p66_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p66_4.signs i (model_adv320B0Span33p66_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p66_4 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p66_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p66_4 valid_adv320B0Span33p66_4
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (129/40 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span33p66_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span33p66_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span33p66_2 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span33p66_3 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span33p66_4 p ha hb X h

#print axioms solution
