-- Prove2me | solution 1 for Hlawka350.advB3Span14p3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:08:18.690149+00:00
-- url     : https://prove2.me/submissions/f9b82ad6-87e4-41d9-9b33-0f47f4d3af22

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB3Span14N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10214737912714, 10214737912717), (10430702935443, 10430702935446), (10647883327935, 10647883327938),
  (10866267636318, 10866267636321), (11085844681995, 11085844681998), (11306603551125, 11306603551128), (11528533584646, 11528533584649),
  (11751624368814, 11751624368817), (11975865726218, 11975865726221), (12201247707246, 12201247707249), (12427760581968, 12427760581971),
  (12655394832411, 12655394832414), (12884141145209, 12884141145212), (13113990404599, 13113990404602), (13344933685738, 13344933685741),
  (13576962248335, 13576962248338), (13810067530572, 13810067530575), (14044241143292, 14044241143295), (14279474864451, 14279474864454),
  (14515760633810, 14515760633813), (14753090547861, 14753090547864), (14991456854962, 14991456854965), (15230851950688, 15230851950691),
  (15471268373367, 15471268373370), (15712698799809, 15712698799812), (15955136041202, 15955136041205), (16198573039180, 16198573039183),
  (16443002862043, 16443002862046), (16688418701129, 16688418701132), (16934813867332, 16934813867335), (17182181787744, 17182181787747),
  (17430516002438, 17430516002441), (17679810161363, 17679810161366), (17930058021361, 17930058021364), (18181253443295, 18181253443298),
  (18433390389274, 18433390389277), (18686462919995, 18686462919998), (18940465192163, 18940465192166), (19195391456016, 19195391456019),
  (19451236052931, 19451236052934), (19707993413114, 19707993413117), (19965658053374, 19965658053377), (20224224574969, 20224224574972),
  (20483687661528, 20483687661531), (20744042077039, 20744042077042), (21005282663909, 21005282663912), (21267404341089, 21267404341092),
  (21530402102252, 21530402102255), (21794271014038, 21794271014041), (22059006214353, 22059006214356), (22324602910725, 22324602910728),
  (22591056378704, 22591056378707), (22858361960321, 22858361960324), (23126515062591, 23126515062594), (23395511156064, 23395511156067),
  (23665345773413, 23665345773416), (23936014508078, 23936014508081), (24207513012937, 24207513012940), (24479836999028, 24479836999031),
  (24752982234299, 24752982234302), (25026944542403, 25026944542406), (25301719801522, 25301719801525), (25577303943229, 25577303943232),
  (25853692951377, 25853692951380)
]

def supportGridAdverse375BLowerB3Span14N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB3Span14N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB3Span14N64 : supportGridAdverse375BLowerB3Span14N64.Valid (37/27:ℚ) (37/27:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (73/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2091327137817/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1420626673069/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12091327137817/10000000000000 : ℝ) ^ (73/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12091327137817/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(73/20:ℚ)) ⟨12091327137817, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6755976905443/5000000000000 : ℝ) ^ (73/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6755976905443/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(73/20:ℚ)) ⟨6755976905443, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (73/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(133029/100000:ℚ),(2002923/1000000:ℚ),(148017/200000:ℚ),(2091327137817/10000000000000:ℚ),(1420626673069/10000000000000:ℚ)⟩
private def cap_adv350B3Span14_3_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_3_0_valid : cap_adv350B3Span14_3_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_3_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_3_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(4697793/12500000:ℚ),(10045983/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_3_1_valid : cap_adv350B3Span14_3_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_3_1) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_3_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_3_2_valid : cap_adv350B3Span14_3_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_3_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_3_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_3_3_valid : cap_adv350B3Span14_3_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_3_3) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_3_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_3_4_valid : cap_adv350B3Span14_3_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_3_4) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_3_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6797200600637/10000000000000:ℚ),(36161373/100000000:ℚ),(36161373/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_3_5_valid : cap_adv350B3Span14_3_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_3_5) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_3 : ChartReplay 64 56 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 2613912179679401916430190252917626821029735449325378627797413443738482285520815359214894165996724364989670073212094173332158366217095378557215945359972283733450840773442765525299825657998751760758733790475519418914571140568027184857819344480928328302521492775813377130281990923885172425384783832640359392085780883343517241649232649439400618723887980511762695957958017342268762498645435558652274006542370240460685671931690082495207335498828346465348845177966284819867872786529055605757459082294396700049746320354281692732788036672315790823255143760696195421897706689538642066284882012947473171898218030184643077651120022100231344305965361481673676608193864221573295389691071229388500631530469197132992729540179596596118984607538811515471253407048379467958705913986949545241645337011569480892455240411719201800524718147538254939519760641982526138787626235439745096470288913712449692180422078512565596523404401780442652329247291081393410723804125214840371621047872052103461783954415098770138477104288660164201568347080458130674669572950100038457829044544651185982394161987384361357254231624584001791447187886345221016189926187434891152875909867477190740167593052666100443377284241195069676748917999456006159961909759392199245015733708124730401468870325581202076077126680216524567191178152638051946512380034975861149108292395797549470916153302478079819450591958565757982903066315198874331711953968729199376918925529016588934857696418424837805322779571331 j.val
  caps := ![cap_adv350B3Span14_3_0,cap_adv350B3Span14_3_1,cap_adv350B3Span14_3_2,cap_adv350B3Span14_3_3,cap_adv350B3Span14_3_4,cap_adv350B3Span14_3_5]
  extra := asRow 0 0

private def leaf_adv350B3Span14_3_0 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 1143611985560309424884468746348410143200475490313411548962574052509439279946078084679524529621503346619889145730891869552711519406481216392916177298526248374769804103763484680235917094044378171573875928381996300637160434318947668586307180600787200 (-310853297976189859419/62500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_3_1 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 2041403633153422110823821800074357390528124493861064269846677512816881870436073880177504868707249537001513381766734220220185901739322803408229392305702014233956759101160382382952576853587226159345594242076019705570893477433370650714207513474724096 (-2489638159227629105337/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_3_2 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 1221390440833214707715480692025665311287185900214554899456094696545743742455068593521620886201130098334089162921140685804398854042378185313979279006102038964695987159560712939906132109299000463500130442061707376167829844185143233993846747308150914 (-621147260591199944907/125000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_3_3 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 1103753694865387959853739032947278680386723465221254528487875079335852707750494998077217886202604115037260474454485121417679568913758941508691127114032555956298919356177772928394957288419429493099524262015517885448107370000250046434227128109371521 (-602875263638900483751/125000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_3_4 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 894242988333763157097242204801321129372962160357770265879623139977731521776509025790075713518163494029265990941040482675475352709794704693260334891348534865121506157023722466001174951252539567047498047228062408401354860131969749409699525651251458 (-2463874349086191851907/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_3_5 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 680002341392333796276910144127349037324293995360739837467954741169662149541279557576805817497820872498540405103268185526052087881029509443714987769207755634140532902030216987607590167765269407073743514274050011547770256624169397278959354768208001 (-603760476804796442367/125000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_3_6 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 618868396208877492906888458272278859445641124479437585765315989936827366295563085971370353723485761031148209544745514194939057756686051808235855886428541695596147524959248321213265124544727157957952948847680002294117395037102620948751556773490947 (-2485109029853393085951/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_3_7 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 1814473259854526411481091753804704183901593014494536772082544404130934965240784479411588140425447628610583546427239217242658035698327177070908270013531932902824815688075646552814262777136171084449301374960243516910712718917344518300136182756442373 (-38777383271974311411/7812500000000000000:ℚ) true)
private def leaf_adv350B3Span14_3_8 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 517360405042274585215256029525878488003424298777425207991123876512760527337878794090081987322571670873671637629418012663429326463316820702489372915266421901843699743701121812552954107175865347970180150750023176640651643906953285688178458996408579 (-2490067912201459849689/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_3_9 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 668762439329254143804244066968838375635473781915728822146314228722098009795924555289387290481593186668067845850329759584074907097527339881054201255969663219379152517040139812365810350656134251978575234995236274534730444994392716978425447999484165 (-61685162222264303241/12500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_3_10 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 970422162020032389943143062439130642426112973660692316337364239879630277480733176502378642763986681307490595826460261401382404704239062150439057298506689771116307331792507469927964952096026447972126493351360033377432997465869150578426243070370053 (-1229221592856323211957/250000000000000000000:ℚ) true)

private def tree_adv350B3Span14_3 : ChartTree 56 6 :=
  .split 0 false
    (.split 2 false
      (.split 1 false
        (.leaf leaf_adv350B3Span14_3_0)
        (.leaf leaf_adv350B3Span14_3_1))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_adv350B3Span14_3_2)
          (.leaf leaf_adv350B3Span14_3_3))
        (.split 0 true
          (.leaf leaf_adv350B3Span14_3_4)
          (.leaf leaf_adv350B3Span14_3_5))))
    (.split 2 false
      (.split 0 true
        (.leaf leaf_adv350B3Span14_3_6)
        (.leaf leaf_adv350B3Span14_3_7))
      (.split 0 true
        (.leaf leaf_adv350B3Span14_3_8)
        (.split 2 true
          (.leaf leaf_adv350B3Span14_3_9)
          (.leaf leaf_adv350B3Span14_3_10))))

private theorem support_adv350B3Span14_3 : ∀ j, ((model_adv350B3Span14_3.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_3_0_valid : leaf_adv350B3Span14_3_0.Valid model_adv350B3Span14_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_adv350B3Span14_3_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_3_1_valid : leaf_adv350B3Span14_3_1.Valid model_adv350B3Span14_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_3_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_3_2_valid : leaf_adv350B3Span14_3_2.Valid model_adv350B3Span14_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true false) leaf_adv350B3Span14_3_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_3_3_valid : leaf_adv350B3Span14_3_3.Valid model_adv350B3Span14_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_adv350B3Span14_3_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_3_4_valid : leaf_adv350B3Span14_3_4.Valid model_adv350B3Span14_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) leaf_adv350B3Span14_3_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_3_5_valid : leaf_adv350B3Span14_3_5.Valid model_adv350B3Span14_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) leaf_adv350B3Span14_3_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_3_6_valid : leaf_adv350B3Span14_3_6.Valid model_adv350B3Span14_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false) leaf_adv350B3Span14_3_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_3_7_valid : leaf_adv350B3Span14_3_7.Valid model_adv350B3Span14_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true) leaf_adv350B3Span14_3_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_3_8_valid : leaf_adv350B3Span14_3_8.Valid model_adv350B3Span14_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) leaf_adv350B3Span14_3_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_3_9_valid : leaf_adv350B3Span14_3_9.Valid model_adv350B3Span14_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) leaf_adv350B3Span14_3_9 (by decide +kernel)
private theorem leaf_adv350B3Span14_3_10_valid : leaf_adv350B3Span14_3_10.Valid model_adv350B3Span14_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) leaf_adv350B3Span14_3_10 (by decide +kernel)

private theorem valid_adv350B3Span14_3 : tree_adv350B3Span14_3.Valid model_adv350B3Span14_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B3Span14_3_0_valid,leaf_adv350B3Span14_3_1_valid⟩,⟨⟨leaf_adv350B3Span14_3_2_valid,leaf_adv350B3Span14_3_3_valid⟩,⟨leaf_adv350B3Span14_3_4_valid,leaf_adv350B3Span14_3_5_valid⟩⟩⟩,⟨⟨leaf_adv350B3Span14_3_6_valid,leaf_adv350B3Span14_3_7_valid⟩,⟨leaf_adv350B3Span14_3_8_valid,⟨leaf_adv350B3Span14_3_9_valid,leaf_adv350B3Span14_3_10_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B3Span14_3 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_3.orders model_adv350B3Span14_3.signs := by
    simpa only [model_adv350B3Span14_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_3.orders model_adv350B3Span14_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_3.orders model_adv350B3Span14_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_3.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_3_0_valid
    · exact cap_adv350B3Span14_3_1_valid
    · exact cap_adv350B3Span14_3_2_valid
    · exact cap_adv350B3Span14_3_3_valid
    · exact cap_adv350B3Span14_3_4_valid
    · exact cap_adv350B3Span14_3_5_valid
  have hExtra : model_adv350B3Span14_3.extra.eval (chartPoint p X)≤model_adv350B3Span14_3.extra.bound := by
    simp only [model_adv350B3Span14_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_3.signs i (model_adv350B3Span14_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_3 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_3 valid_adv350B3Span14_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (73/20 : ℝ)≤p) (hb : p≤(37/10 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,true]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_3 p ha hb X h

#print axioms solution
