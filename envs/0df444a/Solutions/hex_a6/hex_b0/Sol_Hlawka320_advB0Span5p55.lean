-- Prove2me | solution 1 for Hlawka320.advB0Span5p55
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:06:44.212294+00:00
-- url     : https://prove2.me/submissions/f7646d32-0c03-4db3-9177-75b39f5206df

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226475851839, 10226475851842), (10454505610640, 10454505610643), (10684076151220, 10684076151223),
  (10915174654182, 10915174654185), (11147788594375, 11147788594378), (11381905729965, 11381905729968), (11617514092054, 11617514092057),
  (11854601974822, 11854601974825), (12093157926166, 12093157926169), (12333170738780, 12333170738783), (12574629441684, 12574629441687),
  (12817523292139, 12817523292142), (13061841767953, 13061841767956), (13307574560137, 13307574560140), (13554711565900, 13554711565903),
  (13803242881960, 13803242881963), (14053158798148, 14053158798151), (14304449791305, 14304449791308), (14557106519430, 14557106519433),
  (14811119816092, 14811119816095), (15066480685071, 15066480685074), (15323180295226, 15323180295229), (15581209975580, 15581209975583),
  (15840561210599, 15840561210602), (16101225635668, 16101225635671), (16363195032746, 16363195032749), (16626461326191, 16626461326194),
  (16891016578756, 16891016578759), (17156852987731, 17156852987734), (17423962881236, 17423962881239), (17692338714660, 17692338714663),
  (17961973067225, 17961973067228), (18232858638681, 18232858638684), (18504988246130, 18504988246133), (18778354820949, 18778354820952),
  (19052951405840, 19052951405843), (19328771151976, 19328771151979), (19605807316250, 19605807316253), (19884053258622, 19884053258625),
  (20163502439554, 20163502439557), (20444148417536, 20444148417539), (20725984846694, 20725984846697), (21009005474483, 21009005474486),
  (21293204139446, 21293204139449), (21578574769061, 21578574769064), (21865111377648, 21865111377651), (22152808064349, 22152808064352),
  (22441659011168, 22441659011171), (22731658481081, 22731658481084), (23022800816196, 23022800816199), (23315080435982, 23315080435985),
  (23608491835537, 23608491835540), (23903029583930, 23903029583933), (24198688322572, 24198688322575), (24495462763653, 24495462763656),
  (24793347688615, 24793347688618), (25092337946677, 25092337946680), (25392428453399, 25392428453402), (25693614189292, 25693614189295),
  (25995890198462, 25995890198465), (26299251587302, 26299251587305), (26603693523212, 26603693523215), (26909211233362, 26909211233365),
  (27215800003486, 27215800003489)
]

def supportGridAdverse375BLower320B0Span5N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B0Span5N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span5N64 : supportGridAdverse375BLower320B0Span5N64.Valid (13/9:ℚ) (13/9:ℚ) := by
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
private def cap_adv320B0Span5p55_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p55_0_0_valid : cap_adv320B0Span5p55_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p55_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p55_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p55_0_1_valid : cap_adv320B0Span5p55_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p55_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p55_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p55_0_2_valid : cap_adv320B0Span5p55_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p55_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p55_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p55_0_3_valid : cap_adv320B0Span5p55_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p55_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p55_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p55_0_4_valid : cap_adv320B0Span5p55_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p55_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p55_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p55_0_5_valid : cap_adv320B0Span5p55_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p55_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p55_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p55_0_6_valid : cap_adv320B0Span5p55_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p55_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p55_0 : ChartReplay 64 46 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 539246314162295140017175780456482025558589184402576630541286300743045818346328243288619864775114952281703148446401890332461110015764769632082274901822633847927519658576172719340412230055874238356278329074044770352636851229356108753595182674469732321969873524358695691882362960085266072914104783379418413757786710254014788914253948887345397286554829876978209536875869792664376018027615494327294649928562264604065039222226440113028663715445027178074883803879336636752678909065054049128672523020903888809035204698072261127580657200076822535066247373113409337241580495968840928713799600920522031686004025206766180449880111794168753044808518659271744378030279324722180615014788155358005488962441980725064008931576577780572726350148533155874913224014916724520218661124550747929648906537463907924982023164319656489504549913632819141394342266194789780067780686941747102516886838023774899152326287936259807852968035041333832617140219740303230182124818227415991605110591646668163311812682631206840503827269332701190138333304662785889946679691568742335485627472606287094322259751430119217430882786865265762281888458852889514086704114517087520013820644441659756100405144681354915381957322593888720317156 j.val
  caps := ![cap_adv320B0Span5p55_0_0,cap_adv320B0Span5p55_0_1,cap_adv320B0Span5p55_0_2,cap_adv320B0Span5p55_0_3,cap_adv320B0Span5p55_0_4,cap_adv320B0Span5p55_0_5,cap_adv320B0Span5p55_0_6]
  extra := asRow 0 0

private def leaf_adv320B0Span5p55_0_0 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 319021123191135823531925954065784803346159457568628283071104857607416675035084196038184336496202171282641241870955935293503547438391298342556974679952746777428915612667832739633416504381842006736122640172794297423610755895156407097290892201713920 (-30839734541284718451/7812500000000000000:ℚ) true)
private def leaf_adv320B0Span5p55_0_1 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 1051039472343874337312912129502508708191396211356031889846296093152087640644523268178629737751516818782606390438426828997698081050065965658486049818001645948809632276704815523443181686940043417187766052821038904723131585194539185344993902193213698 (-23951281710990504153/6250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p55_0_2 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2090276688657626362530327442553313731870873693028348253783353121519521169358285157416733865377370863980696992313055612307762363975155459814323815182033338825270915966731636524986929584806674821814516954397593060720530579710089835977896996776804482 (-61082817355577543061/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p55_0_3 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 1217188966614147464773018148473991648652143979510177583805042624678493539084866479080317358051113213375302898596308227850215478187801227478504160025787760772280885005100273563276545400728065692527175308825394036772704217177356673077710243441012866 (-1951649426942266714929/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p55_0_4 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2986366455801403204581993390593673790069912840902005854464664057429216002735063183022021228263554278569185604408941027431408003676161266118540676360433672418852787720702110271735614643944366589695325761106863797405284861728168898203284901267701890 (-547944084622689/156250000000000:ℚ) true)
private def leaf_adv320B0Span5p55_0_5 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2113897791175996440077509950412994970715880562514682729983696875428130318685701863820625169319276480227432988833975585388616127241153180331264901605193896818517992355100974295577628655920283763330099489214404904428492688962349781584097076521238658 (-7916451367970553/2000000000000000:ℚ) true)
private def leaf_adv320B0Span5p55_0_6 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 579051962932680772189791157711242352405602235927565539991529281729734379496026259280057821706054123769920996057258791908088405488332951924961999661899836956921012353868628131191847263083465202551252273058409291464887578796613125742620019619127555 (-392542575115887785463/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p55_0_7 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2505106968133566242519621636833902953748593960131088026831220272341344202920400592024148776494005442071990776103795270350059703663244148163196960617850715137257895814729062945579122547322950713676137777739031447249802359832105916106747610324127874 (-194953352012558678667/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p55_0_8 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 905459083501563197726397202997638886941024447536343153067589409604540442818775431227510772650411523774003363447147680856193906077198486662232901577315513010504578529464020945408953465525723734129013260754023235553409724841466691132307493090844802 (-1579534573070176797/400000000000000000:ℚ) true)
private def leaf_adv320B0Span5p55_0_9 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2158632119518823426101030346046382184086898460430640248588312071265261974648583768300089228039444091419046412488229826064406783540126418801134471549818370639365290565883822779656191142971721147944947014340720637114005478344844794117598142754967682 (-1183390312346732433/312500000000000000:ℚ) true)
private def leaf_adv320B0Span5p55_0_10 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3181762825110749741926365697628426650684785962696669555703492271529916778464899317294030872897778442233981389124642650463335592576866931928615771276245631750738388142837041138367655406118380198505499724662163247129439114630370272531649672246853762 (-1832325015849097139793/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p55_0 : ChartTree 46 7 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p55_0_0)
          (.leaf leaf_adv320B0Span5p55_0_1))
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv320B0Span5p55_0_2)
            (.leaf leaf_adv320B0Span5p55_0_3))
          (.leaf leaf_adv320B0Span5p55_0_4)))
      (.leaf leaf_adv320B0Span5p55_0_5))
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv320B0Span5p55_0_6)
          (.split 2 false
            (.leaf leaf_adv320B0Span5p55_0_7)
            (.leaf leaf_adv320B0Span5p55_0_8)))
        (.leaf leaf_adv320B0Span5p55_0_9))
      (.leaf leaf_adv320B0Span5p55_0_10))

private theorem support_adv320B0Span5p55_0 : ∀ j, ((model_adv320B0Span5p55_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p55_0_0_valid : leaf_adv320B0Span5p55_0_0.Valid model_adv320B0Span5p55_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p55_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p55_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p55_0_1_valid : leaf_adv320B0Span5p55_0_1.Valid model_adv320B0Span5p55_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p55_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p55_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p55_0_2_valid : leaf_adv320B0Span5p55_0_2.Valid model_adv320B0Span5p55_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p55_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv320B0Span5p55_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p55_0_3_valid : leaf_adv320B0Span5p55_0_3.Valid model_adv320B0Span5p55_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p55_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span5p55_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p55_0_4_valid : leaf_adv320B0Span5p55_0_4.Valid model_adv320B0Span5p55_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p55_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_adv320B0Span5p55_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p55_0_5_valid : leaf_adv320B0Span5p55_0_5.Valid model_adv320B0Span5p55_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p55_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span5p55_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p55_0_6_valid : leaf_adv320B0Span5p55_0_6.Valid model_adv320B0Span5p55_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p55_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_adv320B0Span5p55_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p55_0_7_valid : leaf_adv320B0Span5p55_0_7.Valid model_adv320B0Span5p55_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p55_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_adv320B0Span5p55_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p55_0_8_valid : leaf_adv320B0Span5p55_0_8.Valid model_adv320B0Span5p55_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p55_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_adv320B0Span5p55_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p55_0_9_valid : leaf_adv320B0Span5p55_0_9.Valid model_adv320B0Span5p55_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p55_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_adv320B0Span5p55_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p55_0_10_valid : leaf_adv320B0Span5p55_0_10.Valid model_adv320B0Span5p55_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p55_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) leaf_adv320B0Span5p55_0_10 (by decide +kernel)

private theorem valid_adv320B0Span5p55_0 : tree_adv320B0Span5p55_0.Valid model_adv320B0Span5p55_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p55_0_0_valid,leaf_adv320B0Span5p55_0_1_valid⟩,⟨⟨leaf_adv320B0Span5p55_0_2_valid,leaf_adv320B0Span5p55_0_3_valid⟩,leaf_adv320B0Span5p55_0_4_valid⟩⟩,leaf_adv320B0Span5p55_0_5_valid⟩,⟨⟨⟨leaf_adv320B0Span5p55_0_6_valid,⟨leaf_adv320B0Span5p55_0_7_valid,leaf_adv320B0Span5p55_0_8_valid⟩⟩,leaf_adv320B0Span5p55_0_9_valid⟩,leaf_adv320B0Span5p55_0_10_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p55_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p55_0.orders model_adv320B0Span5p55_0.signs := by
    simpa only [model_adv320B0Span5p55_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p55_0.orders model_adv320B0Span5p55_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p55_0.orders model_adv320B0Span5p55_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p55_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p55_0_0_valid
    · exact cap_adv320B0Span5p55_0_1_valid
    · exact cap_adv320B0Span5p55_0_2_valid
    · exact cap_adv320B0Span5p55_0_3_valid
    · exact cap_adv320B0Span5p55_0_4_valid
    · exact cap_adv320B0Span5p55_0_5_valid
    · exact cap_adv320B0Span5p55_0_6_valid
  have hExtra : model_adv320B0Span5p55_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p55_0.extra.bound := by
    simp only [model_adv320B0Span5p55_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p55_0.signs i (model_adv320B0Span5p55_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p55_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p55_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p55_0 valid_adv320B0Span5p55_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p55_0 p ha hb X h

#print axioms solution
