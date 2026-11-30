-- Prove2me | solution 1 for Hlawka350.advB0Span2p17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:52:30.964257+00:00
-- url     : https://prove2.me/submissions/4ec54158-c107-4f10-8a69-e43fa232fe40

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10218188848498, 10218188848501), (10437698091100, 10437698091103), (10658515530170, 10658515530173),
  (10880629261682, 10880629261685), (11104027663924, 11104027663927), (11328699386796, 11328699386799), (11554633341661, 11554633341664),
  (11781818691713, 11781818691716), (12010244842831, 12010244842834), (12239901434882, 12239901434885), (12470778333457, 12470778333460),
  (12702865621994, 12702865621997), (12936153594288, 12936153594291), (13170632747346, 13170632747349), (13406293774572, 13406293774575),
  (13643127559271, 13643127559274), (13881125168442, 13881125168445), (14120277846845, 14120277846848), (14360577011341, 14360577011344),
  (14602014245461, 14602014245464), (14844581294229, 14844581294232), (15088270059188, 15088270059191), (15333072593648, 15333072593651),
  (15578981098122, 15578981098125), (15825987915954, 15825987915957), (16074085529126, 16074085529129), (16323266554233, 16323266554236),
  (16573523738611, 16573523738614), (16824849956627, 16824849956630), (17077238206111, 17077238206114), (17330681604917, 17330681604920),
  (17585173387627, 17585173387630), (17840706902370, 17840706902373), (18097275607764, 18097275607767), (18354873069972, 18354873069975),
  (18613492959856, 18613492959859), (18873129050251, 18873129050254), (19133775213319, 19133775213322), (19395425418007, 19395425418010),
  (19658073727593, 19658073727596), (19921714297314, 19921714297317), (20186341372078, 20186341372081), (20451949284254, 20451949284257),
  (20718532451538, 20718532451541), (20986085374885, 20986085374888), (21254602636517, 21254602636520), (21524078897990, 21524078897993),
  (21794508898328, 21794508898331), (22065887452216, 22065887452219), (22338209448252, 22338209448255), (22611469847250, 22611469847253),
  (22885663680601, 22885663680604), (23160786048686, 23160786048689), (23436832119331, 23436832119334), (23713797126317, 23713797126320),
  (23991676367932, 23991676367935), (24270465205566, 24270465205569), (24550159062348, 24550159062351), (24830753421827, 24830753421830),
  (25112243826685, 25112243826688), (25394625877494, 25394625877497), (25677895231506, 25677895231509), (25962047601475, 25962047601478),
  (26247078754522, 26247078754525)
]

def supportGridAdverse375BLowerB0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB0Span2N64 : supportGridAdverse375BLowerB0Span2N64.Valid (71/51:ℚ) (71/51:ℚ) := by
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
private def cap_adv350B0Span2_38_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_38_0_valid : cap_adv350B0Span2_38_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_38_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_38_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_38_1_valid : cap_adv350B0Span2_38_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_38_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_38_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_38_2_valid : cap_adv350B0Span2_38_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_38_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_38_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_38_3_valid : cap_adv350B0Span2_38_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_38_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_38_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_38_4_valid : cap_adv350B0Span2_38_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_38_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_38_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_38_5_valid : cap_adv350B0Span2_38_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_38_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_38_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_38_6_valid : cap_adv350B0Span2_38_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_38_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_38_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_38_7_valid : cap_adv350B0Span2_38_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_38_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_38 : ChartReplay 64 49 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 185309489553000262206127694068751575380155015974251592076324075197614502652436303649803934579779109616941993992021281330459379617546863625426140040668640455070654118735444425877747484377002914583341503013253244392566330407214125164061850805632523318422545019112414398178086512149967783879876903390550343883781482786591405988659286484485818726088155635639015991027748240003410843735979431595323553108206288868303720523912104424994029214177098547770014100895809735140361202388834042220544632882317513939434880032901143516028428415525841481796878694872365421505863016681722343392644456391446088230936892697895378942973470267534113699130024742085972184492127813580237565174576310538331107994888869057385950418935486787599908327238419971506978312922503888956549712078152435829132440051026068780689878899463088153411925242951259094184195476862952966725195050186606702546705106746774843731244201726160471277697508442012162812146532677431552326520516617308676998782602167119816340837126126371805066659189296872386608406419513290622412151355834180584858005324268063481219937378320980261255410452173313539860372788545900477352654328310186312342883609850331023567451484121161857043979609330998773120464883862564590353043906768360717477685349018360788717604378469598853675023593387 j.val
  caps := ![cap_adv350B0Span2_38_0,cap_adv350B0Span2_38_1,cap_adv350B0Span2_38_2,cap_adv350B0Span2_38_3,cap_adv350B0Span2_38_4,cap_adv350B0Span2_38_5,cap_adv350B0Span2_38_6,cap_adv350B0Span2_38_7]
  extra := asRow 0 0

private def leaf_adv350B0Span2_38_0 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 4019233139685549711449283908723140210307641276958067197259604197684400390530529922142145445814418979543579998803218277643108139120997005652444184218051637044546538557666076545155816807806113937499335007699923605954037291015824416692329544395358464 (-72331574328624087/15625000000000000:ℚ) true)
private def leaf_adv350B0Span2_38_1 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 3631272640197224898796968451542549077179432258657121845888394099210199124071173159619636505872414304630710172298991890664652401405847029363492708694965779684864899652409233299929475341932013291359671885251363184760826320323340177946728646774603906 (-209119031643008421/50000000000000000:ℚ) true)
private def leaf_adv350B0Span2_38_2 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 3873437446908465297224199884850817701402543398547376179132516240628916321963503873664140324713737505400053717891357033981596071995134861498440308682966343237367788549984450492213632394682214627982287624645837408063213090989944267237776648522260738 (-278831135582382246393/62500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_38_3 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 3907711562032095670323766853416088134289549838012908751163931000303507778221519491188920768217300988960331062537333922816879554061444932982122656640082756197115040284113541990533945165827143224224738190559680431439631905697296838374364832110575874 (-140649185619732897/31250000000000000:ℚ) true)
private def leaf_adv350B0Span2_38_4 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 3997976369222264305858945567457654579230740133285944657012562844773293774482267809109289485303982185201876359483351708481754384058398435833904182938279051687490808432907798880382354405160476818581035668055303728911631072629812296048523828243038466 (-575592255540178737/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_38_5 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 4011634807004626511068479823161852973068345070959174389234534107201765775599373008471350273768254603093521007156327229790668148240867783851819304190424438857105487459478284800024936872287679978199126318218080069891032693946506975897023100650356998 (-1155117318879764451/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_38_6 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 4019847222139727783716135044439228145879246881898578529739340703128439084743650240249327629763088694957960534494440936824859158565938918625168492330439763597135060800149289771462371496127065907014932697480479672525555323503673577653279591954600075 (-1157482019814371191203/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_38_7 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 4005198063275455679904632864706930256102018014787670812853041283456587332121239335701431264342789113385612797745763497026635330701213878749569927170639910870361939709370301859270891159128603454115032869654999070455090388857368411686349007466717440 (-1153263930682440191391/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_38_8 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 3658349258866913134722555661167527282519480844497628078069724442056258389786105186929168093767987805436812177451290773230768280896128045019688468287128248569346268891841955638857924058773627880279562883735007703372075459371533438716368648084050049 (-453595011900789726711/100000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_38_9 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 3627292981645775252105311781121457874495905105373896914074143883972365440644686473681337033387614589768766672822827647317605325602461629283969108203684901815631790316079600474696394895700098745311369456582637518537739164981458160270858185721135232 (-567380823668423469/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_38_10 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 2147502578303994107358802352880493862135268439625684788666168673632764453252535652631171422291163684111613612398819668865207308216434659271509875424158428187485138838940272233849950673132469716559433959773052045999849035317238365326233992529281287 (-287975837828503095921/62500000000000000000:ℚ) true)

private def tree_adv350B0Span2_38 : ChartTree 49 8 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_adv350B0Span2_38_0)
              (.leaf leaf_adv350B0Span2_38_1))
            (.leaf leaf_adv350B0Span2_38_2))
          (.leaf leaf_adv350B0Span2_38_3))
        (.leaf leaf_adv350B0Span2_38_4))
      (.leaf leaf_adv350B0Span2_38_5))
    (.split 2 true
      (.leaf leaf_adv350B0Span2_38_6)
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv350B0Span2_38_7)
          (.leaf leaf_adv350B0Span2_38_8))
        (.split 0 true
          (.leaf leaf_adv350B0Span2_38_9)
          (.leaf leaf_adv350B0Span2_38_10))))

private theorem support_adv350B0Span2_38 : ∀ j, ((model_adv350B0Span2_38.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_38_0_valid : leaf_adv350B0Span2_38_0.Valid model_adv350B0Span2_38 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_38) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_adv350B0Span2_38_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_38_1_valid : leaf_adv350B0Span2_38_1.Valid model_adv350B0Span2_38 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_38) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B0Span2_38_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_38_2_valid : leaf_adv350B0Span2_38_2.Valid model_adv350B0Span2_38 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_38) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B0Span2_38_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_38_3_valid : leaf_adv350B0Span2_38_3.Valid model_adv350B0Span2_38 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B0Span2_38_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_38_4_valid : leaf_adv350B0Span2_38_4.Valid model_adv350B0Span2_38 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_38) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv350B0Span2_38_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_38_5_valid : leaf_adv350B0Span2_38_5.Valid model_adv350B0Span2_38 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_38) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) leaf_adv350B0Span2_38_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_38_6_valid : leaf_adv350B0Span2_38_6.Valid model_adv350B0Span2_38 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_38) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) leaf_adv350B0Span2_38_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_38_7_valid : leaf_adv350B0Span2_38_7.Valid model_adv350B0Span2_38 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false) leaf_adv350B0Span2_38_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_38_8_valid : leaf_adv350B0Span2_38_8.Valid model_adv350B0Span2_38 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) leaf_adv350B0Span2_38_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_38_9_valid : leaf_adv350B0Span2_38_9.Valid model_adv350B0Span2_38 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv350B0Span2_38_9 (by decide +kernel)
private theorem leaf_adv350B0Span2_38_10_valid : leaf_adv350B0Span2_38_10.Valid model_adv350B0Span2_38 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_adv350B0Span2_38_10 (by decide +kernel)

private theorem valid_adv350B0Span2_38 : tree_adv350B0Span2_38.Valid model_adv350B0Span2_38 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_38_0_valid,leaf_adv350B0Span2_38_1_valid⟩,leaf_adv350B0Span2_38_2_valid⟩,leaf_adv350B0Span2_38_3_valid⟩,leaf_adv350B0Span2_38_4_valid⟩,leaf_adv350B0Span2_38_5_valid⟩,⟨leaf_adv350B0Span2_38_6_valid,⟨⟨leaf_adv350B0Span2_38_7_valid,leaf_adv350B0Span2_38_8_valid⟩,⟨leaf_adv350B0Span2_38_9_valid,leaf_adv350B0Span2_38_10_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B0Span2_38 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_38.orders model_adv350B0Span2_38.signs := by
    simpa only [model_adv350B0Span2_38,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_38.orders model_adv350B0Span2_38.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_38.orders model_adv350B0Span2_38.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_38.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_38_0_valid
    · exact cap_adv350B0Span2_38_1_valid
    · exact cap_adv350B0Span2_38_2_valid
    · exact cap_adv350B0Span2_38_3_valid
    · exact cap_adv350B0Span2_38_4_valid
    · exact cap_adv350B0Span2_38_5_valid
    · exact cap_adv350B0Span2_38_6_valid
    · exact cap_adv350B0Span2_38_7_valid
  have hExtra : model_adv350B0Span2_38.extra.eval (chartPoint p X)≤model_adv350B0Span2_38.extra.bound := by
    simp only [model_adv350B0Span2_38,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_38.signs i (model_adv350B0Span2_38.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_38 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_38,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_38 valid_adv350B0Span2_38
private def cap_adv350B0Span2_39_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_39_3_valid : cap_adv350B0Span2_39_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_39_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_39 : ChartReplay 64 20 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 39536829816376389881477601981007468353901245102696257108631926846155905379102173948766549027728138594221708310950774650161945992396098309258116289667671353946537773521132492534022268956254422195712463454203666872388783228195054948065513451361046411723187540467555409317574223592303467960610310177183448748149650750648490492302634263507168592994934057175013137644080299950863205318083506614984271174320397633672251780672615269416279564273206919003754382625208800652597999461603098434618762521180914814602985655803498280 j.val
  caps := ![cap_adv350B0Span2_38_2,cap_adv350B0Span2_38_0,cap_adv350B0Span2_38_6,cap_adv350B0Span2_39_3,cap_adv350B0Span2_38_3,cap_adv350B0Span2_38_5]
  extra := asRow 0 0

private def leaf_adv350B0Span2_39_0 : ReplayLeaf 20 6 := (decodeReplayLeaf 16 4027923828574622439151950236593947994575763509786371315211203190997511863400306609936265440129573913135074389926163424933303432648662920880069586483417194299711364790817075526980089859896151045048602493004297729742406454064267329454334967540711680 (-2319615221442331989/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_39_1 : ReplayLeaf 20 6 := (decodeReplayLeaf 16 3705241393145925470458795014605197626771949211496615452210093232982667131035626354453359449536992310457289030043010702548185624751751066832007298202164720675900037521384150062798365121600137863153453403636148165058090764208709677399201045838758016 (-533446923782934471/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_39_2 : ReplayLeaf 20 6 := (decodeReplayLeaf 16 3926497702913342013436270601907543330752227761330112715320018772471503155785712373838380702400579973116242332166678071233472358544452870876303377373716093276321722040708144826784805301490324227601137548609214034742972385969363702138913623781007494 (-1130602801493913237/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_39_3 : ReplayLeaf 20 6 := (decodeReplayLeaf 16 3822958285521603341830020681152630162582900485632640520561696072543712506029172558886262761385852276696093907362229592846603293962019906914386356351265476767228154318851768549630164796584604748621087082555575829254887356794633382442246829813100678 (-1100789477463025863/250000000000000000:ℚ) true)

private def tree_adv350B0Span2_39 : ChartTree 20 6 :=
  .split 1 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv350B0Span2_39_0)
        (.leaf leaf_adv350B0Span2_39_1))
      (.leaf leaf_adv350B0Span2_39_2))
    (.leaf leaf_adv350B0Span2_39_3)

private theorem support_adv350B0Span2_39 : ∀ j, ((model_adv350B0Span2_39.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_39_0_valid : leaf_adv350B0Span2_39_0.Valid model_adv350B0Span2_39 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_39) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv350B0Span2_39_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_39_1_valid : leaf_adv350B0Span2_39_1.Valid model_adv350B0Span2_39 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_39) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B0Span2_39_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_39_2_valid : leaf_adv350B0Span2_39_2.Valid model_adv350B0Span2_39 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_39) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B0Span2_39_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_39_3_valid : leaf_adv350B0Span2_39_3.Valid model_adv350B0Span2_39 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_39) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B0Span2_39_3 (by decide +kernel)

private theorem valid_adv350B0Span2_39 : tree_adv350B0Span2_39.Valid model_adv350B0Span2_39 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B0Span2_39_0_valid,leaf_adv350B0Span2_39_1_valid⟩,leaf_adv350B0Span2_39_2_valid⟩,leaf_adv350B0Span2_39_3_valid⟩

theorem middlePrimal_replay_adv350B0Span2_39 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_39.orders model_adv350B0Span2_39.signs := by
    simpa only [model_adv350B0Span2_39,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_39.orders model_adv350B0Span2_39.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_39.orders model_adv350B0Span2_39.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_39.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_38_2_valid
    · exact cap_adv350B0Span2_38_0_valid
    · exact cap_adv350B0Span2_38_6_valid
    · exact cap_adv350B0Span2_39_3_valid
    · exact cap_adv350B0Span2_38_3_valid
    · exact cap_adv350B0Span2_38_5_valid
  have hExtra : model_adv350B0Span2_39.extra.eval (chartPoint p X)≤model_adv350B0Span2_39.extra.bound := by
    simp only [model_adv350B0Span2_39,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_39.signs i (model_adv350B0Span2_39.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_39 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_39,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_39 valid_adv350B0Span2_39
private def cap_adv350B0Span2_40_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(890377/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_40_1_valid : cap_adv350B0Span2_40_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_40_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_40_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1224946585231/1250000000000:ℚ),(890747/10000000:ℚ),(4872883/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_40_2_valid : cap_adv350B0Span2_40_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_40_2) (p:=(7/2:ℚ)) (caps:=![⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_40 : ChartReplay 64 41 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 46408445050629324017387977174585292561379007465732891610487821554654157982313737427227280140496120783316132638364225150158170429467443031181210912491417105886596705563713682679029700073807922292646631161883720222177953264004498751631969060189663481281514017802711934895876469582620592314407722219535973612242356468817688828956853771058936267672945675811324197359574211254239367290313980333523577292433336698606671084524323900435246730481199157116741281889208265698461189588751748026342077145961891171276860772455713084961168224753238188526676733401259851924342902082146786642796474406527641074160471481072156972750766168776906299604847074386863643923842388601816705435419339441074032443186171077924742554164652126152684554373196689577229170512157092181954753812723849573774519656429031529518281198641924039009859223244976748686018824564831062316824180306710104141510429940567003430906200530990217823896764499889657604765285867458863877451404647718966576914210853552989149773807633636086424566077535634884694640455274899165809192605910447429777610657635728332704 j.val
  caps := ![cap_adv350B0Span2_38_0,cap_adv350B0Span2_40_1,cap_adv350B0Span2_40_2,cap_adv350B0Span2_38_1,cap_adv350B0Span2_38_2,cap_adv350B0Span2_38_3,cap_adv350B0Span2_38_6,cap_adv350B0Span2_39_3,cap_adv350B0Span2_38_5]
  extra := asRow 0 0

private def leaf_adv350B0Span2_40_0 : ReplayLeaf 41 9 := (decodeReplayLeaf 16 4026488720796464170540082820184827989077425272524306005421604396078831170493853849331947581051803170500035980105241778101424366956172490201069014195127372040248308681149909097787884601468692063855422906326138316660254874134710091204265688173740288 (-1159394400439419483/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_40_1 : ReplayLeaf 41 9 := (decodeReplayLeaf 16 3989339076542517983390345033637073036671718729374255229610696325696110097967838136169976962339894796982746025581830343883386698806496918425455293418938573369446856825946262755192780848320779351946152998602384143053607798893449471646270122321059968 (-9189579639867699/2000000000000000:ℚ) true)
private def leaf_adv350B0Span2_40_2 : ReplayLeaf 41 9 := (decodeReplayLeaf 16 3686564232625566418348339611601984707247419218949642375265675770519742175170714078814050541312144022271721354676520773984705571506032395508056815013840862002744759381532909066368425734237237500328006588031462672498244001993298703915071598006227074 (-530757960842379/125000000000000:ℚ) true)
private def leaf_adv350B0Span2_40_3 : ReplayLeaf 41 9 := (decodeReplayLeaf 16 3885993474367166775210817860269454309956597249002538611979784025369740759313681664033992081414924143192944856742779123628920233672063677437056053446603942439435148968409332364548497395518448862289217191688447950720153570768217856654374653174665476 (-2237879893951789544871/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_40_4 : ReplayLeaf 41 9 := (decodeReplayLeaf 16 3840093181188114262141294636264750151351017993482631564289254600645401810148688141671365285409243011285456369905424348873500305020239712962676600714059399224414522981328956127835325517204348160046844095951524547269931920948223629488025738218868864 (-442289333537575011/100000000000000000:ℚ) true)
private def leaf_adv350B0Span2_40_5 : ReplayLeaf 41 9 := (decodeReplayLeaf 16 3783692718797129734896595789586794179338194110670496648826355286985101491145204541762088596226608078096127600409535747900122031211928242251622344438231880215251615548081338806897041403659509179385056167574640201935183274148270198189257348313043207 (-2178966545370984186843/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_40_6 : ReplayLeaf 41 9 := (decodeReplayLeaf 16 3861814707047985306731680845560564204257883265643585093544269382171226465910420676382407544091536695998575960982875256967205986072288088493507317772082873999799312394525558709071770436920350369014945737030605890152259154540368008807147096831488130 (-2223955722037046913/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_40_7 : ReplayLeaf 41 9 := (decodeReplayLeaf 16 3987223388494372921821059472655874716491511201843074031071791524819086023383848292984150295848436513689459864856416897617224974471002546670986882019782712891802618853039621711580149824862715626283931266803170557600244908478514035634599545590067330 (-2296176525050173887/500000000000000000:ℚ) true)

private def tree_adv350B0Span2_40 : ChartTree 41 9 :=
  .split 2 false
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.leaf leaf_adv350B0Span2_40_0)
                (.leaf leaf_adv350B0Span2_40_1))
              (.leaf leaf_adv350B0Span2_40_2))
            (.leaf leaf_adv350B0Span2_40_3))
          (.leaf leaf_adv350B0Span2_40_4))
        (.leaf leaf_adv350B0Span2_40_5))
      (.leaf leaf_adv350B0Span2_40_6))
    (.leaf leaf_adv350B0Span2_40_7)

private theorem support_adv350B0Span2_40 : ∀ j, ((model_adv350B0Span2_40.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_40_0_valid : leaf_adv350B0Span2_40_0.Valid model_adv350B0Span2_40 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_40) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_adv350B0Span2_40_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_40_1_valid : leaf_adv350B0Span2_40_1.Valid model_adv350B0Span2_40 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_40) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv350B0Span2_40_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_40_2_valid : leaf_adv350B0Span2_40_2.Valid model_adv350B0Span2_40 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_40) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B0Span2_40_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_40_3_valid : leaf_adv350B0Span2_40_3.Valid model_adv350B0Span2_40 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_40) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B0Span2_40_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_40_4_valid : leaf_adv350B0Span2_40_4.Valid model_adv350B0Span2_40 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_40) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B0Span2_40_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_40_5_valid : leaf_adv350B0Span2_40_5.Valid model_adv350B0Span2_40 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_40) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B0Span2_40_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_40_6_valid : leaf_adv350B0Span2_40_6.Valid model_adv350B0Span2_40 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_40) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) leaf_adv350B0Span2_40_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_40_7_valid : leaf_adv350B0Span2_40_7.Valid model_adv350B0Span2_40 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_40) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv350B0Span2_40_7 (by decide +kernel)

private theorem valid_adv350B0Span2_40 : tree_adv350B0Span2_40.Valid model_adv350B0Span2_40 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_40_0_valid,leaf_adv350B0Span2_40_1_valid⟩,leaf_adv350B0Span2_40_2_valid⟩,leaf_adv350B0Span2_40_3_valid⟩,leaf_adv350B0Span2_40_4_valid⟩,leaf_adv350B0Span2_40_5_valid⟩,leaf_adv350B0Span2_40_6_valid⟩,leaf_adv350B0Span2_40_7_valid⟩

theorem middlePrimal_replay_adv350B0Span2_40 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_40.orders model_adv350B0Span2_40.signs := by
    simpa only [model_adv350B0Span2_40,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_40.orders model_adv350B0Span2_40.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_40.orders model_adv350B0Span2_40.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_40.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_38_0_valid
    · exact cap_adv350B0Span2_40_1_valid
    · exact cap_adv350B0Span2_40_2_valid
    · exact cap_adv350B0Span2_38_1_valid
    · exact cap_adv350B0Span2_38_2_valid
    · exact cap_adv350B0Span2_38_3_valid
    · exact cap_adv350B0Span2_38_6_valid
    · exact cap_adv350B0Span2_39_3_valid
    · exact cap_adv350B0Span2_38_5_valid
  have hExtra : model_adv350B0Span2_40.extra.eval (chartPoint p X)≤model_adv350B0Span2_40.extra.bound := by
    simp only [model_adv350B0Span2_40,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_40.signs i (model_adv350B0Span2_40.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_40 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_40,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_40 valid_adv350B0Span2_40
private def model_adv350B0Span2_41 : ChartReplay 64 27 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 531427670815484769935199344238731847579300441010048158236019409233634510334906538098634237825258230359907952416431439909433533417678602656584023993310755341545495008876745628205029889903027840374258441145461367077402878106396475781369304900355685429584760409562531049874299075993857257597712250075244398139073160803494347877099861519100946397237768662057339185066335175508795462173672769064477262996278271871309054641107235070290269897858437853542332284052518262033074359687645263401540056201006659514594586050313291659860461506408853651289439699583608862228052292763801059495301903863303918195845053555040916330369393647982677594337758836833410729194967732916587626464636718791715240575208148402197 j.val
  caps := ![cap_adv350B0Span2_38_2,cap_adv350B0Span2_38_0,cap_adv350B0Span2_38_6,cap_adv350B0Span2_38_3,cap_adv350B0Span2_39_3,cap_adv350B0Span2_38_5,cap_adv350B0Span2_38_4]
  extra := asRow 0 0

private def leaf_adv350B0Span2_41_0 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 4027705346914219806016298931939429750758049009692465433175780012066089600138426904271539479851278395818156501682145210428788713476851499335655182895730379665815379115180530378266302462001345692871589368486624376729457815605686970809027133720068352 (-1159744702774776891/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_41_1 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3685348544197340051695041987604676512732075361978392386849651287419853365416659075784588604544202576265292638955857798873496057983052662872929062667639497049017482207216210113878000257011330406596557283593722319929081804281026981141220370670043264 (-106116586079635244589/25000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_41_2 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3859640752014346360759693927223241694003816890946539434636008234535280351849514564774013269789193733220407986804262269038032287470980028940285701783420147656031140004841210802700404055998044848059513219744078602268928638169707286116938574316658820 (-2222703795016397061/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_41_3 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3911661631269497841925138561829340359477956639425066971521699516502795177559504650496922110468113373723118470197923809352545047537923069948282308685720368990466818329869924720962471889624124202514905334707426235980027122166527211283082419666825476 (-450532347004823725389/100000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_41_4 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3745217832721579309208965447097194478957601269355933264493830724284817310571702068552459874091658294708721687314200497721853397296117912011433494751304752439239183936641760732641420521312956194353881859162616182771732700833438624434887256026693766 (-2156809503627270189/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_41_5 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3777730159453703545300935973467850042103224750403392204943232484562764304584877061641984723481320757147728304076165107667790361568732256129079653970787314006676846821647015396254743399706336313545942859641594871899479747001687455223891712513261698 (-43510655977284009/10000000000000000:ℚ) true)

private def tree_adv350B0Span2_41 : ChartTree 27 7 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_adv350B0Span2_41_0)
            (.leaf leaf_adv350B0Span2_41_1))
          (.leaf leaf_adv350B0Span2_41_2))
        (.leaf leaf_adv350B0Span2_41_3))
      (.leaf leaf_adv350B0Span2_41_4))
    (.leaf leaf_adv350B0Span2_41_5)

private theorem support_adv350B0Span2_41 : ∀ j, ((model_adv350B0Span2_41.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_41_0_valid : leaf_adv350B0Span2_41_0.Valid model_adv350B0Span2_41 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_41) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_adv350B0Span2_41_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_41_1_valid : leaf_adv350B0Span2_41_1.Valid model_adv350B0Span2_41 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_41) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv350B0Span2_41_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_41_2_valid : leaf_adv350B0Span2_41_2.Valid model_adv350B0Span2_41 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_41) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B0Span2_41_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_41_3_valid : leaf_adv350B0Span2_41_3.Valid model_adv350B0Span2_41 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_41) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B0Span2_41_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_41_4_valid : leaf_adv350B0Span2_41_4.Valid model_adv350B0Span2_41 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_41) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350B0Span2_41_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_41_5_valid : leaf_adv350B0Span2_41_5.Valid model_adv350B0Span2_41 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_41) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B0Span2_41_5 (by decide +kernel)

private theorem valid_adv350B0Span2_41 : tree_adv350B0Span2_41.Valid model_adv350B0Span2_41 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B0Span2_41_0_valid,leaf_adv350B0Span2_41_1_valid⟩,leaf_adv350B0Span2_41_2_valid⟩,leaf_adv350B0Span2_41_3_valid⟩,leaf_adv350B0Span2_41_4_valid⟩,leaf_adv350B0Span2_41_5_valid⟩

theorem middlePrimal_replay_adv350B0Span2_41 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_41.orders model_adv350B0Span2_41.signs := by
    simpa only [model_adv350B0Span2_41,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_41.orders model_adv350B0Span2_41.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_41.orders model_adv350B0Span2_41.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_41.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_38_2_valid
    · exact cap_adv350B0Span2_38_0_valid
    · exact cap_adv350B0Span2_38_6_valid
    · exact cap_adv350B0Span2_38_3_valid
    · exact cap_adv350B0Span2_39_3_valid
    · exact cap_adv350B0Span2_38_5_valid
    · exact cap_adv350B0Span2_38_4_valid
  have hExtra : model_adv350B0Span2_41.extra.eval (chartPoint p X)≤model_adv350B0Span2_41.extra.bound := by
    simp only [model_adv350B0Span2_41,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_41.signs i (model_adv350B0Span2_41.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_41 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_41,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_41 valid_adv350B0Span2_41
private def model_adv350B0Span2_42 : ChartReplay 64 23 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 6750842888326148165517358627451292975408856239975979760395486779324332732072027560145437484950216728018682319695685678770131476559067125638409344960016637872041345435400838021314722509088468168031683753061230837009005649881710676844439834627918477175371640246901121439366086391129438457782744027261125861210246894330748306975930945444468079357030994272280579224897412147801671791438921563526646576180248662311466802194872919137362783651762151181232901979227872245797955017186113853299995520571741323806372082689300919959023845935291310672729380227365868921628338221662141359181922063944639356353 j.val
  caps := ![cap_adv350B0Span2_39_3,cap_adv350B0Span2_38_0,cap_adv350B0Span2_38_1,cap_adv350B0Span2_38_3,cap_adv350B0Span2_38_2,cap_adv350B0Span2_38_6,cap_adv350B0Span2_38_5]
  extra := asRow 0 0

private def leaf_adv350B0Span2_42_0 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 4024564816304059157163546716908946976391418734278363072090653318162221894058650827169843510473720895473218181670920777826821130837191106688951126752432595803953365327544029307005879231339691928248713131843797138110453749607837286935847994170102016 (-23176808412114393/5000000000000000:ℚ) true)
private def leaf_adv350B0Span2_42_1 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 3773218205812605277312077654605346976907696782264515891626901072387724377127815727770044074651945779596418626751611868024919400644629616635930679325511508530388931042180093584212630249414634136949369242134870893979861995737143754035094946087075968 (-1086467213808739329/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_42_2 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 3926911927263052848064936553226376607084608786940059013060269897082568671387526395893691525581530965660180123984193474737747072813470034279713066365004965436911518716023889433387731231635759408649076335325841067529829014699180963263684878633095296 (-565361041812252531/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_42_3 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 3932481933303675162018296247464087367284789095308043393558573926983862301474678514374787831333099108353356028669773299674085471922243806489168337962825132771684020689516172163091427737280147668100868041728634629005983333912979444032745613760360576 (-452930367230458473/100000000000000000:ℚ) true)
private def leaf_adv350B0Span2_42_4 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 3927037942317062551068131926270372101439390635472524870468110385475841743483498319380496053666852998178160826287807391325512952866503672678010554595846742953233541919968802749184765664324446658005635790382413205462558402096496533824702857806086272 (-2261516694655508037/500000000000000000:ℚ) true)

private def tree_adv350B0Span2_42 : ChartTree 23 7 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 2 true
          (.leaf leaf_adv350B0Span2_42_0)
          (.leaf leaf_adv350B0Span2_42_1))
        (.leaf leaf_adv350B0Span2_42_2))
      (.leaf leaf_adv350B0Span2_42_3))
    (.leaf leaf_adv350B0Span2_42_4)

private theorem support_adv350B0Span2_42 : ∀ j, ((model_adv350B0Span2_42.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_42_0_valid : leaf_adv350B0Span2_42_0.Valid model_adv350B0Span2_42 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_42) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_adv350B0Span2_42_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_42_1_valid : leaf_adv350B0Span2_42_1.Valid model_adv350B0Span2_42 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_42) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B0Span2_42_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_42_2_valid : leaf_adv350B0Span2_42_2.Valid model_adv350B0Span2_42 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_42) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B0Span2_42_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_42_3_valid : leaf_adv350B0Span2_42_3.Valid model_adv350B0Span2_42 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_42) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv350B0Span2_42_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_42_4_valid : leaf_adv350B0Span2_42_4.Valid model_adv350B0Span2_42 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_42) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B0Span2_42_4 (by decide +kernel)

private theorem valid_adv350B0Span2_42 : tree_adv350B0Span2_42.Valid model_adv350B0Span2_42 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B0Span2_42_0_valid,leaf_adv350B0Span2_42_1_valid⟩,leaf_adv350B0Span2_42_2_valid⟩,leaf_adv350B0Span2_42_3_valid⟩,leaf_adv350B0Span2_42_4_valid⟩

theorem middlePrimal_replay_adv350B0Span2_42 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_42.orders model_adv350B0Span2_42.signs := by
    simpa only [model_adv350B0Span2_42,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_42.orders model_adv350B0Span2_42.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_42.orders model_adv350B0Span2_42.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_42.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_39_3_valid
    · exact cap_adv350B0Span2_38_0_valid
    · exact cap_adv350B0Span2_38_1_valid
    · exact cap_adv350B0Span2_38_3_valid
    · exact cap_adv350B0Span2_38_2_valid
    · exact cap_adv350B0Span2_38_6_valid
    · exact cap_adv350B0Span2_38_5_valid
  have hExtra : model_adv350B0Span2_42.extra.eval (chartPoint p X)≤model_adv350B0Span2_42.extra.bound := by
    simp only [model_adv350B0Span2_42,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_42.signs i (model_adv350B0Span2_42.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_42 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_42,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_42 valid_adv350B0Span2_42
private def model_adv350B0Span2_43 : ChartReplay 64 21 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 1012758271309650317109139594993960122218122223049787936483537183331122245416035177920872970440588474113389904128385716128303082431542034752609033429706841370664922422029576920733454703403075946655081466345525254785287223426627662247615505632096697652527465367595212739668573958016163134521074446112014682028550211400165426307253282004740782776950926302564212626385078072684399295419134965530693020259200094669416900136101133866385456202305077027256735516263741361967684884123584184194866143179496600868205425819332863876208726460248927486341034 j.val
  caps := ![cap_adv350B0Span2_38_0,cap_adv350B0Span2_39_3,cap_adv350B0Span2_38_3,cap_adv350B0Span2_38_5]
  extra := asRow 0 0

private def leaf_adv350B0Span2_43_0 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 4027668959351084190238672674136159043138216855207171453770653896259548516327015315265059325100909267499996205734192046572910512938104451438506550001272378641529193863540704914506264116128089545534769525610897127113684294854618849666651051181310464 (-23194684161042081/5000000000000000:ℚ) true)
private def leaf_adv350B0Span2_43_1 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3875013833242420132100780586827058496044055716210421835694378526407639788101821120801643187698096955929330558132303734276038420175728843235636830562728556279271169793694275348338734261038559482914562529316943174371948237357030109606177524403429504 (-2231556871441817889/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_43_2 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3839694194293258938800919963741809696761793503660851773744362761245257314398849864693115190619903745631006766607689212589655600206881102348225575889445718962501644234660705396462363647860072676136627258916567187138377870853203589531686969854509184 (-1105608430588195263/250000000000000000:ℚ) true)

private def tree_adv350B0Span2_43 : ChartTree 21 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B0Span2_43_0)
      (.leaf leaf_adv350B0Span2_43_1))
    (.leaf leaf_adv350B0Span2_43_2)

private theorem support_adv350B0Span2_43 : ∀ j, ((model_adv350B0Span2_43.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_43_0_valid : leaf_adv350B0Span2_43_0.Valid model_adv350B0Span2_43 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_43) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B0Span2_43_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_43_1_valid : leaf_adv350B0Span2_43_1.Valid model_adv350B0Span2_43 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_43) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B0Span2_43_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_43_2_valid : leaf_adv350B0Span2_43_2.Valid model_adv350B0Span2_43 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_43) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B0Span2_43_2 (by decide +kernel)

private theorem valid_adv350B0Span2_43 : tree_adv350B0Span2_43.Valid model_adv350B0Span2_43 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B0Span2_43_0_valid,leaf_adv350B0Span2_43_1_valid⟩,leaf_adv350B0Span2_43_2_valid⟩

theorem middlePrimal_replay_adv350B0Span2_43 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_43.orders model_adv350B0Span2_43.signs := by
    simpa only [model_adv350B0Span2_43,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_43.orders model_adv350B0Span2_43.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_43.orders model_adv350B0Span2_43.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_43.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_38_0_valid
    · exact cap_adv350B0Span2_39_3_valid
    · exact cap_adv350B0Span2_38_3_valid
    · exact cap_adv350B0Span2_38_5_valid
  have hExtra : model_adv350B0Span2_43.extra.eval (chartPoint p X)≤model_adv350B0Span2_43.extra.bound := by
    simp only [model_adv350B0Span2_43,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_43.signs i (model_adv350B0Span2_43.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_43 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_43,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_43 valid_adv350B0Span2_43
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B0Span2_38 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_39 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_40 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_41 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_42 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_43 p ha hb X h

#print axioms solution
