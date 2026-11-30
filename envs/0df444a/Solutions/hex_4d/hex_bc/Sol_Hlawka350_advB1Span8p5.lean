-- Prove2me | solution 1 for Hlawka350.advB1Span8p5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:56:20.79444+00:00
-- url     : https://prove2.me/submissions/5114dcf2-67bf-4915-a9f1-d074c41796da

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB1Span8N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10216994161888, 10216994161891), (10435276160345, 10435276160348), (10654833951583, 10654833951586),
  (10875655783062, 10875655783065), (11097730182258, 11097730182261), (11321045946013, 11321045946016), (11545592130443, 11545592130446),
  (11771358041364, 11771358041367), (11998333225189, 11998333225192), (12226507460289, 12226507460292), (12455870748772, 12455870748775),
  (12686413308658, 12686413308661), (12918125566432, 12918125566435), (13150998149940, 13150998149943), (13385021881624, 13385021881627),
  (13620187772061, 13620187772064), (13856487013800, 13856487013803), (14093910975466, 14093910975469), (14332451196135, 14332451196138),
  (14572099379949, 14572099379952), (14812847390963, 14812847390966), (15054687248215, 15054687248218), (15297611120997, 15297611121000),
  (15541611324335, 15541611324338), (15786680314642, 15786680314645), (16032810685556, 16032810685559), (16279995163943, 16279995163946),
  (16528226606060, 16528226606063), (16777497993866, 16777497993869), (17027802431485, 17027802431488), (17279133141793, 17279133141796),
  (17531483463147, 17531483463150), (17784846846230, 17784846846233), (18039216851017, 18039216851020), (18294587143849, 18294587143852),
  (18550951494624, 18550951494627), (18808303774077, 18808303774080), (19066637951166, 19066637951169), (19325948090550, 19325948090553),
  (19586228350152, 19586228350155), (19847472978808, 19847472978811), (20109676314003, 20109676314006), (20372832779674, 20372832779677),
  (20636936884098, 20636936884101), (20901983217843, 20901983217846), (21167966451787, 21167966451790), (21434881335213, 21434881335216),
  (21702722693950, 21702722693953), (21971485428588, 21971485428591), (22241164512742, 22241164512745), (22511754991375, 22511754991378),
  (22783251979169, 22783251979172), (23055650658958, 23055650658961), (23328946280192, 23328946280195), (23603134157469, 23603134157472),
  (23878209669089, 23878209669092), (24154168255673, 24154168255676), (24431005418811, 24431005418814), (24708716719748, 24708716719751),
  (24987297778122, 24987297778125), (25266744270722, 25266744270725), (25547051930295, 25547051930298), (25828216544385, 25828216544388),
  (26110233954195, 26110233954198)
]

def supportGridAdverse375BLowerB1Span8N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB1Span8N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB1Span8N64 : supportGridAdverse375BLowerB1Span8N64.Valid (18/13:ℚ) (18/13:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (71/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (43123633421/200000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (183852673621/1250000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (243123633421/200000000000 : ℝ) ^ (71/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(243123633421/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(71/20:ℚ)) ⟨243123633421, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6813501530009/5000000000000 : ℝ) ^ (71/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6813501530009/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(71/20:ℚ)) ⟨6813501530009, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (71/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(25843/20000:ℚ),(257049/125000:ℚ),(733837/1000000:ℚ),(43123633421/200000000000:ℚ),(183852673621/1250000000000:ℚ)⟩
private def cap_adv350B1Span8_5_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(819191/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_5_0_valid : cap_adv350B1Span8_5_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_5_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_5_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_5_1_valid : cap_adv350B1Span8_5_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_5_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_5_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9807493171543/10000000000000:ℚ),(1064933/12500000:ℚ),(814943/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_5_2_valid : cap_adv350B1Span8_5_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_5_2) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_5_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_5_3_valid : cap_adv350B1Span8_5_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_5_3) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_5_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(4645997/100000000:ℚ),(1064933/12500000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_5_4_valid : cap_adv350B1Span8_5_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_5_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_5_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_5_5_valid : cap_adv350B1Span8_5_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_5_5) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_5_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_5_6_valid : cap_adv350B1Span8_5_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_5_6) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_5_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_5_7_valid : cap_adv350B1Span8_5_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_5_7) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_5_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_5_8_valid : cap_adv350B1Span8_5_8.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_5_8) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_5_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21561817/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_5_9_valid : cap_adv350B1Span8_5_9.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_5_9) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_5_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3380962111371/5000000000000:ℚ),(36921651/100000000:ℚ),(36921651/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_5_10_valid : cap_adv350B1Span8_5_10.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_5_10) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_5 : ChartReplay 64 143 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 706108905905345871284621146606869229010035939625829637136283685035455652006340321013910526467952681686452745818090345108109915798708174434259629502785391113343471927159127872860674214981764500567975817275962435733851595854094386225621506284774956045770484716299360981104583757484470757896525120766631970315733065159808723011443861093459512858669917798584089214069275216845582673051745177335436441065118901689844949758456362353990949460703565203813686418836255700125512873241295794822228365796418593730434478255586763538190849635008086180247104409994767513766610804601522435379305968404189777753454730309794789287544315422300728139164175816853661753530960233654890388229012448251089728229447769611195744505432312406368072251674294934510038619626986528726055736853039314903071225835273886799763237178146138013111986206518230201994825128607181669126457799643479662669478051600948033171430959196370076898391081851217887648008692514633776697971542974326444607081348040817070196923374893760059696112729416648139932342976389494768323038470865339698204560859603089664844457668292245025718060509845289301875414705752273934265849374953274877492312276257630510423741645021360545344449445696963315935589769779081116237781166154094354008824571879660278759769693068101572426801336916880498370701258298883317643028485114679619331187223625885404634288289152154306268621923936442808523236124117819125802513515499149648808478068700602466459386310886433894531881628654720282817330555398995356074229763740016793648981307791332777313852980693597934108931054171623103471525100656836215719841917893374157990627396365356669908630964853589689557526958505968090513775262210508324016942155594792126137139126641668148534066245865122866859735665635917383127115682195066483910899503870970417135787901495944754673414353463518523768544352644879043516810892633291318508443296962843487288487805676412177832869080009032397458566262211664127734618196138495551526655874290422083322095082212196981014712061732203373703453248060632407973378318996968401527934121144821981869381132748402423101007505289827167474681974632712518349528315433417762018136256712868646955302083715176082660552316514373392832935298686625494123589072992014801945544408303745710369913242360692847805252614939592607044458951839338270611178446677193670731404733373406502970781608136760731043699955814451451190216747832053734920067585019548223933616826795826396301290761170360657576632391694015622383837789801037858253476978593049668929781352280981358170198594586284713360610173569140914072249158389947288827915481387784995870927367992041600702292751110912641285927015523060044656150642134395028537201535355461414793287670936685151621129984170263240961007431924127385022876196893287882708786171849184621316680797901971652325994601133010127132834981862368156007148101987363021135462553103487503897128440994829095069858678730810976668060037651303483004059920417807630390210564356881895120795523406493808572798200834282374876483706271830496492427908489147969909574324497506438055934890598140121772748138060879488911691466241810855104143512897804980604078629708341415152318643357917319093929975473057403965638844206427747048953952451139177944435710296834048256842144758239891192644147009374687690271973698714097015377670422455138614524764189589669582661866880358360818700487997517541323373243279338683301998713464319271959607832360012230901800197527842098101599533339463352789492980177279783025471241948056655609741130046498827960878691659866287797712994767340746107109907092381672733728537276588473891601803737415115063558142540502500485184877568937102401371610891208728519758367333801725822109040985331154588741088336670004792099470610972841705509883433302190260236224301987 j.val
  caps := ![cap_adv350B1Span8_5_0,cap_adv350B1Span8_5_1,cap_adv350B1Span8_5_2,cap_adv350B1Span8_5_3,cap_adv350B1Span8_5_4,cap_adv350B1Span8_5_5,cap_adv350B1Span8_5_6,cap_adv350B1Span8_5_7,cap_adv350B1Span8_5_8,cap_adv350B1Span8_5_9,cap_adv350B1Span8_5_10]
  extra := asRow 0 0

private def leaf_adv350B1Span8_5_0 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 4125887457506972532116010915791385764970551100113156556928982503849877493951839482966700713578609310415909585507984817463075095026824255777022265301436758825928227333784590155352445956327555615754523690110036205424829355952718423603159736009195776 (-475206174301069053/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_1 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 4109648003247389872866116490844418565266882222123730750550994554738033596747863411289984045899311535689112284754366751975039160622268379429474564278580403267641633867958256803063596630518215721849827202647267130547370452429788682377368329691169024 (-473335765078723719/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_2 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 4122476663936829010244058941949388616608487524335698431739936275385535394013515379341788972051946650236792191913468266262429252028678217396063816919472572958658551088830751518943532480456954722514764849836350881020869071019953053299188866292551808 (-593516669518616962671/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_3 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 4094505150845770899544931459305340080556680374422142874771803518117931377135209156744785414369717978883020874619449514387270625446222728858742119437214823410870585007122582983627126087861167435991244809119130624834848565363265902704487205565382786 (-117897916370609637/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_4 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 4103671456701813869844776905967688854650596653034572391072454816379317453423351264306587077100510161221483600002477083037300170258159074897548078772507166188859023415425153278300767773017602334322102808935500829486437890049951223445442984404943105 (-2363237034736379277387/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_5 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 3742958365612226105521786066807842547963801831085076755677356546777604968725222044177370696680376341303236992405344531266730485189056851865410459046895062511626342932083296382768957085870068376523467758027808502611323468406174604825903780308549889 (-431101665403368297/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_6 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 3404252899876769000339334279820961539786543528551034314164050032435677541360858088318624571807363002808479125960095316043907090376386146784780229896070330362715639702322112686772512169354784768971974362042630394227933781753798247348997468230615297 (-19604533746671511/5000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_7 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 3930931281337922646739533076451161642282160816645388110056225005870266692026686603285459688366749954977415714069595828357195698473378364549053073863022344539461994379785677935687601491677300918396270621149966842344482520213906791139560098929184898 (-1131879400273818594807/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_8 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 4058270925995119641921321925384115027908397871107694343218580669254798322412814610723833486141201569336217413723683908149272653610910968606144811872365870968040957432160418642062454995946416894876834723447683258543886980444497894035098715857977608 (-467418327523874319/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_9 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 4090521246644507607990723141004233708891917814595189306729770765665949477684274844958406894433273408431723450038308805022336807704342267076607957185221331128597196617267397887528210380472833564863814817380589926189942242514656247357935246563946624 (-94226562216424629/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_10 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 3961830677891367971206386472542113380966246792969489969146428876176522057135712859713133296464605629239810184343386416241728369406463284592275245943631034318373658199120520374867006106643566191230517391774630185738272598348041728721902302560092421 (-456310651053300987/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_11 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 3921425662106812703898185371630400942366133366628713363359957004481192267468367892865232857402482258138363582853942666859106863570838785318740272116375977163304767156422061927778784224665704068525431763492164193504561163471890601728813198456488202 (-459432569760489513/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_12 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 3652143916076108785134809183228376443586888970563592796083347311577639901397608390072406563351349444333035941399639560439533554793005899728011266022040109509439712281804560224592145049792265580892143348671280842824016688187403155667575628680495370 (-57244900086597759/12500000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_13 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 4096453018515044769844798255836524705876256033406176227091846477752448007351770310857417613974619765319688868906006984290547221582434539772762870863115067387443193234566822121644898069868879253408974051988945068794878064891632628360511572117180546 (-235908005002163619/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_14 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 3937535376601199597449560314304680314337834465678023485375683552333576794004364573277753911911876993635628915890952303596566600672233967684759597563735593742623753578987065454283608938074560141898632785387214997068996760184913769066298066369519745 (-56689049585521581/12500000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_15 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 3992211089337098834854839776922994651813788079057839400874673285562311316468370929218596035375965810380371463068690288310533716145819971332656690583339233881276480922662885830797820581194735540875953192870307249313559766360853242341505745482907777 (-230560260313722741/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_16 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 3693346436805608438802305519764264225841839901897723836039244433992246588420462087301370911530478459791070186718682646355802061768918419735411998068541585556456422430709198753102694908049574137871409871643937484686339042271619374359034438968213633 (-458894119459712787/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_17 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 3881445159209864134364787700701747169977363433143421235810937842598061254738638735807705793850426631731038265918787886966472330606973380777157181247348120952843301711976519183535316001221394878352202602479953713784193945006886790668655436878676229 (-59344839159272937/12500000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_18 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 2829595836394152088589910652967162415378052897324983351895465923757267085619525151051338450121719322197756707275240021457830813475737218171535126406592233318538398030735202323002481795318099904725110621795711326985548825572608161459843833916391690 (-590742381287985368793/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_19 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 3325075333684871101159864578748493123713727199303769103228651206149442147880091825308884551954741565956253720524715667994032884614543993607901697450177346870380829579547727682163173698739558874364409888908060160471345039481320248577506647386140933 (-1177048771097844176283/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_20 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 2703930358251303806796063179893281557343229223040720585900177395171995790720262105327600916211966316294503558923983895698368935456129276303095961731297223662444756239367365816859352950357923335562836647689968932662735468567610227707045250341572739 (-45886591187802159/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_21 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 1751358888337573081855066879462589460224970948529284488648700731612223063850002496468217944556822067884329483928795198149517795041090651125087608513028134874176678582035579122214380742962933216294880411196652762523861421196625460012469689561936003 (-107877751220010992139/25000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_5_22 : ReplayLeaf 143 11 := (decodeReplayLeaf 16 2293023996893663315444504696630041497609724363812909032186010445658947354099873077972500152170769668757815290946211470462462717893458169889539641616208396224495063369191414967669253092101651105692382755195754115215083460494830233526940852180582666 (-147918718303528229289/31250000000000000000:ℚ) true)

private def tree_adv350B1Span8_5 : ChartTree 143 11 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.split 1 true
                (.split 0 true
                  (.split 0 false
                    (.split 1 false
                      (.leaf leaf_adv350B1Span8_5_0)
                      (.leaf leaf_adv350B1Span8_5_1))
                    (.leaf leaf_adv350B1Span8_5_2))
                  (.leaf leaf_adv350B1Span8_5_3))
                (.leaf leaf_adv350B1Span8_5_4))
              (.leaf leaf_adv350B1Span8_5_5))
            (.leaf leaf_adv350B1Span8_5_6))
          (.leaf leaf_adv350B1Span8_5_7))
        (.leaf leaf_adv350B1Span8_5_8))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350B1Span8_5_9)
          (.leaf leaf_adv350B1Span8_5_10))
        (.split 1 true
          (.leaf leaf_adv350B1Span8_5_11)
          (.leaf leaf_adv350B1Span8_5_12))))
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350B1Span8_5_13)
          (.leaf leaf_adv350B1Span8_5_14))
        (.split 0 true
          (.leaf leaf_adv350B1Span8_5_15)
          (.leaf leaf_adv350B1Span8_5_16)))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350B1Span8_5_17)
          (.leaf leaf_adv350B1Span8_5_18))
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350B1Span8_5_19)
              (.leaf leaf_adv350B1Span8_5_20))
            (.leaf leaf_adv350B1Span8_5_21))
          (.leaf leaf_adv350B1Span8_5_22))))

private def supportIndex_adv350B1Span8_5 {n : ℕ} (start : ℕ) (h : start+n≤143)
    (j : Fin n) : Fin 143 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv350B1Span8_5_through64 : ∀ j : Fin 64, ((model_adv350B1Span8_5.support (supportIndex_adv350B1Span8_5 0 (by decide) j)).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem support_adv350B1Span8_5_through128 : ∀ j : Fin 64, ((model_adv350B1Span8_5.support (supportIndex_adv350B1Span8_5 64 (by decide) j)).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem support_adv350B1Span8_5_through143 : ∀ j : Fin 15, ((model_adv350B1Span8_5.support (supportIndex_adv350B1Span8_5 128 (by decide) j)).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem support_adv350B1Span8_5 : ∀ j, ((model_adv350B1Span8_5.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv350B1Span8_5 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv350B1Span8_5_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv350B1Span8_5 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv350B1Span8_5_through128 a
    rwa [hEq] at hValid
  by_cases ht143 : j.val<143
  · let a : Fin 15 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv350B1Span8_5 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv350B1Span8_5_through143 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv350B1Span8_5_0_valid : leaf_adv350B1Span8_5_0.Valid model_adv350B1Span8_5 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv350B1Span8_5_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_1_valid : leaf_adv350B1Span8_5_1.Valid model_adv350B1Span8_5 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B1Span8_5_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_2_valid : leaf_adv350B1Span8_5_2.Valid model_adv350B1Span8_5 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B1Span8_5_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_3_valid : leaf_adv350B1Span8_5_3.Valid model_adv350B1Span8_5 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B1Span8_5_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_4_valid : leaf_adv350B1Span8_5_4.Valid model_adv350B1Span8_5 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv350B1Span8_5_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_5_valid : leaf_adv350B1Span8_5_5.Valid model_adv350B1Span8_5 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_adv350B1Span8_5_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_6_valid : leaf_adv350B1Span8_5_6.Valid model_adv350B1Span8_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_adv350B1Span8_5_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_7_valid : leaf_adv350B1Span8_5_7.Valid model_adv350B1Span8_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B1Span8_5_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_8_valid : leaf_adv350B1Span8_5_8.Valid model_adv350B1Span8_5 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv350B1Span8_5_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_9_valid : leaf_adv350B1Span8_5_9.Valid model_adv350B1Span8_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_adv350B1Span8_5_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_10_valid : leaf_adv350B1Span8_5_10.Valid model_adv350B1Span8_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_adv350B1Span8_5_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_11_valid : leaf_adv350B1Span8_5_11.Valid model_adv350B1Span8_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv350B1Span8_5_11 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_12_valid : leaf_adv350B1Span8_5_12.Valid model_adv350B1Span8_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv350B1Span8_5_12 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_13_valid : leaf_adv350B1Span8_5_13.Valid model_adv350B1Span8_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_adv350B1Span8_5_13 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_14_valid : leaf_adv350B1Span8_5_14.Valid model_adv350B1Span8_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B1Span8_5_14 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_15_valid : leaf_adv350B1Span8_5_15.Valid model_adv350B1Span8_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) leaf_adv350B1Span8_5_15 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_16_valid : leaf_adv350B1Span8_5_16.Valid model_adv350B1Span8_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_adv350B1Span8_5_16 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_17_valid : leaf_adv350B1Span8_5_17.Valid model_adv350B1Span8_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false) leaf_adv350B1Span8_5_17 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_18_valid : leaf_adv350B1Span8_5_18.Valid model_adv350B1Span8_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true) leaf_adv350B1Span8_5_18 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_19_valid : leaf_adv350B1Span8_5_19.Valid model_adv350B1Span8_5 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false) leaf_adv350B1Span8_5_19 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_20_valid : leaf_adv350B1Span8_5_20.Valid model_adv350B1Span8_5 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_adv350B1Span8_5_20 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_21_valid : leaf_adv350B1Span8_5_21.Valid model_adv350B1Span8_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_adv350B1Span8_5_21 (by decide +kernel)
private theorem leaf_adv350B1Span8_5_22_valid : leaf_adv350B1Span8_5_22.Valid model_adv350B1Span8_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) leaf_adv350B1Span8_5_22 (by decide +kernel)

private theorem valid_adv350B1Span8_5 : tree_adv350B1Span8_5.Valid model_adv350B1Span8_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_5_0_valid,leaf_adv350B1Span8_5_1_valid⟩,leaf_adv350B1Span8_5_2_valid⟩,leaf_adv350B1Span8_5_3_valid⟩,leaf_adv350B1Span8_5_4_valid⟩,leaf_adv350B1Span8_5_5_valid⟩,leaf_adv350B1Span8_5_6_valid⟩,leaf_adv350B1Span8_5_7_valid⟩,leaf_adv350B1Span8_5_8_valid⟩,⟨⟨leaf_adv350B1Span8_5_9_valid,leaf_adv350B1Span8_5_10_valid⟩,⟨leaf_adv350B1Span8_5_11_valid,leaf_adv350B1Span8_5_12_valid⟩⟩⟩,⟨⟨⟨leaf_adv350B1Span8_5_13_valid,leaf_adv350B1Span8_5_14_valid⟩,⟨leaf_adv350B1Span8_5_15_valid,leaf_adv350B1Span8_5_16_valid⟩⟩,⟨⟨leaf_adv350B1Span8_5_17_valid,leaf_adv350B1Span8_5_18_valid⟩,⟨⟨⟨leaf_adv350B1Span8_5_19_valid,leaf_adv350B1Span8_5_20_valid⟩,leaf_adv350B1Span8_5_21_valid⟩,leaf_adv350B1Span8_5_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_5 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_5.orders model_adv350B1Span8_5.signs := by
    simpa only [model_adv350B1Span8_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_5.orders model_adv350B1Span8_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_5.orders model_adv350B1Span8_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_5.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_5_0_valid
    · exact cap_adv350B1Span8_5_1_valid
    · exact cap_adv350B1Span8_5_2_valid
    · exact cap_adv350B1Span8_5_3_valid
    · exact cap_adv350B1Span8_5_4_valid
    · exact cap_adv350B1Span8_5_5_valid
    · exact cap_adv350B1Span8_5_6_valid
    · exact cap_adv350B1Span8_5_7_valid
    · exact cap_adv350B1Span8_5_8_valid
    · exact cap_adv350B1Span8_5_9_valid
    · exact cap_adv350B1Span8_5_10_valid
  have hExtra : model_adv350B1Span8_5.extra.eval (chartPoint p X)≤model_adv350B1Span8_5.extra.bound := by
    simp only [model_adv350B1Span8_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_5.signs i (model_adv350B1Span8_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_5 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_5 valid_adv350B1Span8_5
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (71/20 : ℝ)≤p) (hb : p≤(18/5 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,true]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_5 p ha hb X h

#print axioms solution
