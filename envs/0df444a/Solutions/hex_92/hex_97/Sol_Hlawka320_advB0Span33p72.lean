-- Prove2me | solution 1 for Hlawka320.advB0Span33p72
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T20:38:54.543403+00:00
-- url     : https://prove2.me/submissions/44510934-d735-43fc-9804-90f66ebdb4c6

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
private def cap_adv320B0Span33p72_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(3200791/50000000:ℚ),(23977431/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p72_0_0_valid : cap_adv320B0Span33p72_0_0.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p72_0_0) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p72_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(23977431/100000000:ℚ),(23977431/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p72_0_1_valid : cap_adv320B0Span33p72_0_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p72_0_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p72_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(3200791/50000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p72_0_2_valid : cap_adv320B0Span33p72_0_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p72_0_2) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p72_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8242415064533/10000000000000:ℚ),(41553281/100000000:ℚ),(5987939/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p72_0_3_valid : cap_adv320B0Span33p72_0_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p72_0_3) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p72_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8242415062647/10000000000000:ℚ),(22795529/100000000:ℚ),(41553281/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p72_0_4_valid : cap_adv320B0Span33p72_0_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p72_0_4) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p72_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8242415062647/10000000000000:ℚ),(41553281/100000000:ℚ),(22795529/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p72_0_5_valid : cap_adv320B0Span33p72_0_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p72_0_5) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p72_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6659164164533/10000000000000:ℚ),(39603119/100000000:ℚ),(39603119/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p72_0_6_valid : cap_adv320B0Span33p72_0_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p72_0_6) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p72_0 : ChartReplay 128 25 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 18837797218110850969611738966108845666898986360944777315221687685809258438681134368683369624530123480223775994249638892934600858673406501657310794815616153265492937705345763517763686516351761406807724460502800637059222461308927406591414375124287139843542901156030065770045018195539187369161982112480198475098666206018186786791594424630299488561332218331467733540507895966500243614345569044191879028280409522587904629923711215592053745039753136300475931226230682739072262921234772438471042718183419018896054108899965286121629385026969948637165455761098756768991940361257519037953800323992557722100956553539801498862295477271053481355609871356873596 j.val
  caps := ![cap_adv320B0Span33p72_0_0,cap_adv320B0Span33p72_0_1,cap_adv320B0Span33p72_0_2,cap_adv320B0Span33p72_0_3,cap_adv320B0Span33p72_0_4,cap_adv320B0Span33p72_0_5,cap_adv320B0Span33p72_0_6]
  extra := asRow 0 0

private def leaf_adv320B0Span33p72_0_0 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 3496121546866565919735323608332478332340789565485437803611853397294167423254354239547190218074230891546207814646675430195739954921275046394381268954187554898537868971345454040409790856847359559932946517208119877532590676131135126496786039979692288 (-86574438004609989661941/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p72_0_1 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 3410162766278017442457430013363024754437793355501202474205080933549587216124765726844283170854646610846446241002433763327503616385077121601541282440419005120902747176964354511979704796890482156105962971331260928854676308947789877193683257315873024 (-21111460397285670428013/5375000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p72_0_2 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 3431000363474628455220451710592076127635793214820020189300529521238087849058192231250574855003521458710944650058658201027839967064883127320587619873793784417437185223064731643600605719535482853418362035862478321731010046049512132116016571960201345 (-42480921605980747211829/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p72_0_3 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 3383538869322616759754238867941296597794372829062864725383927389696000736459382379036958427569610388358110203165194474424716204030943817865989530968997942256009300405760207837267948348634318583614332179056627453656960462682959399718144032030515461 (-41893276842147916633941/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p72_0_4 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 3300966320047920766292230157417330096743021539380889556377688875863095117090736577298812241382206245486331229089128962706791952279401443248315914633642934511683126054520366988292357786591041244391838708460505831033297715014214710674623816362217600 (-81741809972419370661717/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p72_0_5 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 2749699218614620845004376998127068078969116901544392196777043459066268979086909908982407013450507074360690898325289318847976095829539066772487316849183192556017756741774036782497943412394829880461289282608544057067570619362486392776574738588397830 (-86011675147189746058737/21500000000000000000000:ℚ) true)

private def tree_adv320B0Span33p72_0 : ChartTree 25 7 :=
  .split 0 false
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv320B0Span33p72_0_0)
        (.leaf leaf_adv320B0Span33p72_0_1))
      (.leaf leaf_adv320B0Span33p72_0_2))
    (.split 2 false
      (.leaf leaf_adv320B0Span33p72_0_3)
      (.split 0 true
        (.leaf leaf_adv320B0Span33p72_0_4)
        (.leaf leaf_adv320B0Span33p72_0_5)))

private theorem support_adv320B0Span33p72_0 : ∀ j, ((model_adv320B0Span33p72_0.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p72_0_0_valid : leaf_adv320B0Span33p72_0_0.Valid model_adv320B0Span33p72_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv320B0Span33p72_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p72_0_1_valid : leaf_adv320B0Span33p72_0_1.Valid model_adv320B0Span33p72_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span33p72_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p72_0_2_valid : leaf_adv320B0Span33p72_0_2.Valid model_adv320B0Span33p72_0 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true) leaf_adv320B0Span33p72_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p72_0_3_valid : leaf_adv320B0Span33p72_0_3.Valid model_adv320B0Span33p72_0 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false) leaf_adv320B0Span33p72_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p72_0_4_valid : leaf_adv320B0Span33p72_0_4.Valid model_adv320B0Span33p72_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) leaf_adv320B0Span33p72_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p72_0_5_valid : leaf_adv320B0Span33p72_0_5.Valid model_adv320B0Span33p72_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true) leaf_adv320B0Span33p72_0_5 (by decide +kernel)

private theorem valid_adv320B0Span33p72_0 : tree_adv320B0Span33p72_0.Valid model_adv320B0Span33p72_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B0Span33p72_0_0_valid,leaf_adv320B0Span33p72_0_1_valid⟩,leaf_adv320B0Span33p72_0_2_valid⟩,⟨leaf_adv320B0Span33p72_0_3_valid,⟨leaf_adv320B0Span33p72_0_4_valid,leaf_adv320B0Span33p72_0_5_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span33p72_0 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p72_0.orders model_adv320B0Span33p72_0.signs := by
    simpa only [model_adv320B0Span33p72_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p72_0.orders model_adv320B0Span33p72_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p72_0.orders model_adv320B0Span33p72_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p72_0.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p72_0_0_valid
    · exact cap_adv320B0Span33p72_0_1_valid
    · exact cap_adv320B0Span33p72_0_2_valid
    · exact cap_adv320B0Span33p72_0_3_valid
    · exact cap_adv320B0Span33p72_0_4_valid
    · exact cap_adv320B0Span33p72_0_5_valid
    · exact cap_adv320B0Span33p72_0_6_valid
  have hExtra : model_adv320B0Span33p72_0.extra.eval (chartPoint p X)≤model_adv320B0Span33p72_0.extra.bound := by
    simp only [model_adv320B0Span33p72_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p72_0.signs i (model_adv320B0Span33p72_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p72_0 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p72_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p72_0 valid_adv320B0Span33p72_0
private def cap_adv320B0Span33p72_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(706563/50000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p72_1_0_valid : cap_adv320B0Span33p72_1_0.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p72_1_0) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p72_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p72_1_2_valid : cap_adv320B0Span33p72_1_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p72_1_2) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p72_1_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1950115433653/2000000000000:ℚ),(11390039/100000000:ℚ),(1402143/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p72_1_3_valid : cap_adv320B0Span33p72_1_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p72_1_3) (p:=(129/40:ℚ)) (caps:=![⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p72_1_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9750577186457/10000000000000:ℚ),(11390039/100000000:ℚ),(1588499/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p72_1_4_valid : cap_adv320B0Span33p72_1_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p72_1_4) (p:=(129/40:ℚ)) (caps:=![⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p72_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(3200791/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p72_1_5_valid : cap_adv320B0Span33p72_1_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p72_1_5) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p72_1_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9750577186457/10000000000000:ℚ),(1588499/25000000:ℚ),(11390039/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p72_1_6_valid : cap_adv320B0Span33p72_1_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p72_1_6) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p72_1_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8242415064533/10000000000000:ℚ),(5987939/100000000:ℚ),(41553281/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p72_1_9_valid : cap_adv320B0Span33p72_1_9.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p72_1_9) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p72_1_13 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(23977431/100000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p72_1_13_valid : cap_adv320B0Span33p72_1_13.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p72_1_13) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p72_1 : ChartReplay 128 50 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 10608150568445014703457585859085212050384087966695087210110010681463312147270908504970412967340532847082524758043022836574974130952405299308532603438940159958681070112422980860526609305042827416109476216687105887238431460540545515987504818156578211561138514737663756119739377471821033974928569426141003158893795154085522869085128781787030280317349910039314661453874783870427434856003238212531096122303282231508876967139755706818057336631750351111006789092423225309789884882232020578895798614351900784275034558303732892360465540187137177064283905331574244516609054596352415963423776836353821325077825669412748613687385372702428964502623233573519422053306341505023663861064163410013935833223497369375014603334074208989887994883348687241542090457853492651757199096607376050715108356832190324852646952936073514747079022372057286549745323065953613455212075599757364899942060870715970889600037689862795100170521495190237996574267174279045351703828043566423179690252641488870387713680005781028524192511493256379999542150312603663048394746018099803680200996055321419760775543671981442295011317737787743638996425040488645653148673917518055182052254806388385168122455095261728585983030463900208604177592910621646975445035348681288165792173678843061150950637780579810230674732432339968614568263880586452972 j.val
  caps := ![cap_adv320B0Span33p72_1_0,cap_adv320B0Span33p72_0_2,cap_adv320B0Span33p72_1_2,cap_adv320B0Span33p72_1_3,cap_adv320B0Span33p72_1_4,cap_adv320B0Span33p72_1_5,cap_adv320B0Span33p72_1_6,cap_adv320B0Span33p72_0_3,cap_adv320B0Span33p72_0_4,cap_adv320B0Span33p72_1_9,cap_adv320B0Span33p72_0_0,cap_adv320B0Span33p72_0_1,cap_adv320B0Span33p72_0_5,cap_adv320B0Span33p72_1_13]
  extra := asRow 0 0

private def leaf_adv320B0Span33p72_1_0 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3497724761539838933267053503582152188096386849056997394780204150877197813337886436492057122864775669089169165518574226700590782852947741489837745890093630455485262559685876766149919887407699966757762170038961658201881622844033276819805983655383296 (-86614138188629297488059/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p72_1_1 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3470011060975564990921288162123604348906586223646777206087748160642818559426713621119345766225245381856764148727564588403144636685697759712756623995000245045293077474334004445452803761144399426004711079373534533274157534898201249058821734015488256 (-85927864621659180599211/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p72_1_2 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3409031183391212638606161355923387576326956360494890713057389057404697059206243782091338136867141760183395055145217035698809884633335607372045828987435296783855634855375972178149369251088287122805884842340809389872605517653040849076209183890133120 (-8441781996642150757971/2150000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p72_1_3 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3457218553426879158892178957385804215477682399627335170644025071626049445512812493391044367276405938010998901618994133747012527522832599662551535589554510636694164404268978088377845190022245536609950535492098580226455977126257709156219068454588673 (-42805542682731406438059/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p72_1_4 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3151990036480215185020001407013583694026727434589867393760096490167114638899681337023912383228026756810406445603988268455227762588961452817195937701616087195430958099060978719718478567729011013871048957379128152166574641756408882845117867036491906 (-78052713356730349579599/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p72_1_5 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 2971024709031778768621382174445209597177320224301749950298246268337087890048608060119184847139759692634973458536042845930407264442023818289998616820759459272237791004242256872647043791242838245266808028359329167190613123771749046773640189290541186 (-36785733794683253788059/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p72_1_6 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3306632725781574020743861564040488897058491493578536328567541465905827952863088718831388438337802686812830225294512398874482717926689911267739145083396244307607768797900087086123020386386094192799990364028140175523399001129520469453530440384827522 (-81882127251761451323769/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p72_1_7 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3447752395296807802233512000732486255516164400550944812855755732295370585520685415514015839829773311792942222064295815953593533069812235226076323515467813748385082255724708547046235869256477181794958117572535169988310841940315027852408558493946122 (-85376672717595250346967/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p72_1_8 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3429705596562738458947905943397941761951341184950452837883937076918575996638201519731270479726096941976223563097826365999601909379617704380847312686035961416513396435582588815488498531757049655288789835401197585565109656953375439951207903436574848 (-1698595579876810983/430000000000000000:ℚ) true)
private def leaf_adv320B0Span33p72_1_9 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3471550642995481185226487242614962740212661129752171695742296639077330074440035640979466195187646447144867341690935846802526777036175937175804427671293665652984377815178890066325541888687293188706988917039105631743422703014268663908527182898843914 (-859659891048793143/215000000000000000:ℚ) true)
private def leaf_adv320B0Span33p72_1_10 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3319859539864063979611479963078320794966380267485315610379752219439128520979111005076907375875720726558761377516950272426812529572564981855989136032314642995907133790027453654937739309332906710361466034496766736319763755803535631647346397653352576 (-82209663887168596017993/21500000000000000000000:ℚ) true)

private def tree_adv320B0Span33p72_1 : ChartTree 50 14 :=
  .split 2 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 true
            (.split 1 false
              (.split 2 true
                (.split 0 false
                  (.split 2 false
                    (.leaf leaf_adv320B0Span33p72_1_0)
                    (.leaf leaf_adv320B0Span33p72_1_1))
                  (.leaf leaf_adv320B0Span33p72_1_2))
                (.leaf leaf_adv320B0Span33p72_1_3))
              (.leaf leaf_adv320B0Span33p72_1_4))
            (.leaf leaf_adv320B0Span33p72_1_5))
          (.leaf leaf_adv320B0Span33p72_1_6))
        (.leaf leaf_adv320B0Span33p72_1_7))
      (.leaf leaf_adv320B0Span33p72_1_8))
    (.split 0 false
      (.leaf leaf_adv320B0Span33p72_1_9)
      (.leaf leaf_adv320B0Span33p72_1_10))

private theorem support_adv320B0Span33p72_1 : ∀ j, ((model_adv320B0Span33p72_1.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p72_1_0_valid : leaf_adv320B0Span33p72_1_0.Valid model_adv320B0Span33p72_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_adv320B0Span33p72_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p72_1_1_valid : leaf_adv320B0Span33p72_1_1.Valid model_adv320B0Span33p72_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span33p72_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p72_1_2_valid : leaf_adv320B0Span33p72_1_2.Valid model_adv320B0Span33p72_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span33p72_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p72_1_3_valid : leaf_adv320B0Span33p72_1_3.Valid model_adv320B0Span33p72_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span33p72_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p72_1_4_valid : leaf_adv320B0Span33p72_1_4.Valid model_adv320B0Span33p72_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span33p72_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p72_1_5_valid : leaf_adv320B0Span33p72_1_5.Valid model_adv320B0Span33p72_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span33p72_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span33p72_1_6_valid : leaf_adv320B0Span33p72_1_6.Valid model_adv320B0Span33p72_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_adv320B0Span33p72_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span33p72_1_7_valid : leaf_adv320B0Span33p72_1_7.Valid model_adv320B0Span33p72_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span33p72_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span33p72_1_8_valid : leaf_adv320B0Span33p72_1_8.Valid model_adv320B0Span33p72_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span33p72_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span33p72_1_9_valid : leaf_adv320B0Span33p72_1_9.Valid model_adv320B0Span33p72_1 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) leaf_adv320B0Span33p72_1_9 (by decide +kernel)
private theorem leaf_adv320B0Span33p72_1_10_valid : leaf_adv320B0Span33p72_1_10.Valid model_adv320B0Span33p72_1 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p72_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true) leaf_adv320B0Span33p72_1_10 (by decide +kernel)

private theorem valid_adv320B0Span33p72_1 : tree_adv320B0Span33p72_1.Valid model_adv320B0Span33p72_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span33p72_1_0_valid,leaf_adv320B0Span33p72_1_1_valid⟩,leaf_adv320B0Span33p72_1_2_valid⟩,leaf_adv320B0Span33p72_1_3_valid⟩,leaf_adv320B0Span33p72_1_4_valid⟩,leaf_adv320B0Span33p72_1_5_valid⟩,leaf_adv320B0Span33p72_1_6_valid⟩,leaf_adv320B0Span33p72_1_7_valid⟩,leaf_adv320B0Span33p72_1_8_valid⟩,⟨leaf_adv320B0Span33p72_1_9_valid,leaf_adv320B0Span33p72_1_10_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span33p72_1 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p72_1.orders model_adv320B0Span33p72_1.signs := by
    simpa only [model_adv320B0Span33p72_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p72_1.orders model_adv320B0Span33p72_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p72_1.orders model_adv320B0Span33p72_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p72_1.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p72_1_0_valid
    · exact cap_adv320B0Span33p72_0_2_valid
    · exact cap_adv320B0Span33p72_1_2_valid
    · exact cap_adv320B0Span33p72_1_3_valid
    · exact cap_adv320B0Span33p72_1_4_valid
    · exact cap_adv320B0Span33p72_1_5_valid
    · exact cap_adv320B0Span33p72_1_6_valid
    · exact cap_adv320B0Span33p72_0_3_valid
    · exact cap_adv320B0Span33p72_0_4_valid
    · exact cap_adv320B0Span33p72_1_9_valid
    · exact cap_adv320B0Span33p72_0_0_valid
    · exact cap_adv320B0Span33p72_0_1_valid
    · exact cap_adv320B0Span33p72_0_5_valid
    · exact cap_adv320B0Span33p72_1_13_valid
  have hExtra : model_adv320B0Span33p72_1.extra.eval (chartPoint p X)≤model_adv320B0Span33p72_1.extra.bound := by
    simp only [model_adv320B0Span33p72_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p72_1.signs i (model_adv320B0Span33p72_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p72_1 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p72_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p72_1 valid_adv320B0Span33p72_1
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
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,false,true]]]
    OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span33p72_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span33p72_1 p ha hb X h

#print axioms solution
