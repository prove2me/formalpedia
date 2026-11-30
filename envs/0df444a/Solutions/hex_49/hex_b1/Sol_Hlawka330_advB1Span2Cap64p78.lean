-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p78
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:27:51.611757+00:00
-- url     : https://prove2.me/submissions/0f663d46-a5b2-4c6f-b51b-b5864961c614

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B1Span2N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110856949009, 10110856949012), (10222072544842, 10222072544845), (10333645175571, 10333645175574),
  (10445573248784, 10445573248787), (10557855191201, 10557855191204), (10670489448300, 10670489448303), (10783474483958, 10783474483961),
  (10896808780095, 10896808780098), (11010490836334, 11010490836337), (11124519169663, 11124519169666), (11238892314114, 11238892314117),
  (11353608820441, 11353608820444), (11468667255814, 11468667255817), (11584066203516, 11584066203519), (11699804262653, 11699804262656),
  (11815880047862, 11815880047865), (11932292189037, 11932292189040), (12049039331054, 12049039331057), (12166120133507, 12166120133510),
  (12283533270446, 12283533270449), (12401277430131, 12401277430134), (12519351314776, 12519351314779), (12637753640317, 12637753640320),
  (12756483136172, 12756483136175), (12875538545011, 12875538545014), (12994918622537, 12994918622540), (13114622137260, 13114622137263),
  (13234647870290, 13234647870293), (13354994615122, 13354994615125), (13475661177439, 13475661177442), (13596646374905, 13596646374908),
  (13717949036974, 13717949036977), (13839568004700, 13839568004703), (13961502130549, 13961502130552), (14083750278217, 14083750278220),
  (14206311322453, 14206311322456), (14329184148882, 14329184148885), (14452367653838, 14452367653841), (14575860744194, 14575860744197),
  (14699662337201, 14699662337204), (14823771360327, 14823771360330), (14948186751101, 14948186751104), (15072907456961, 15072907456964),
  (15197932435100, 15197932435103), (15323260652325, 15323260652328), (15448891084911, 15448891084914), (15574822718457, 15574822718460),
  (15701054547753, 15701054547756), (15827585576642, 15827585576645), (15954414817891, 15954414817894), (16081541293056, 16081541293059),
  (16208964032359, 16208964032362), (16336682074564, 16336682074567), (16464694466851, 16464694466854), (16593000264700, 16593000264703),
  (16721598531773, 16721598531776), (16850488339798, 16850488339801), (16979668768456, 16979668768459), (17109138905273, 17109138905276),
  (17238897845507, 17238897845510), (17368944692047, 17368944692050), (17499278555305, 17499278555308), (17629898553113, 17629898553116),
  (17760803810627, 17760803810630), (17891993460222, 17891993460225), (18023466641400, 18023466641403), (18155222500695, 18155222500698),
  (18287260191577, 18287260191580), (18419578874362, 18419578874365), (18552177716121, 18552177716124), (18685055890595, 18685055890598),
  (18818212578104, 18818212578107), (18951646965465, 18951646965468), (19085358245907, 19085358245910), (19219345618989, 19219345618992),
  (19353608290521, 19353608290524), (19488145472482, 19488145472485), (19622956382945, 19622956382948), (19758040245997, 19758040246000),
  (19893396291668, 19893396291671), (20029023755855, 20029023755858), (20164921880248, 20164921880251), (20301089912260, 20301089912263),
  (20437527104961, 20437527104964), (20574232716999, 20574232717002), (20711206012543, 20711206012546), (20848446261210, 20848446261213),
  (20985952738001, 20985952738004), (21123724723236, 21123724723239), (21261761502492, 21261761502495), (21400062366541, 21400062366544),
  (21538626611285, 21538626611288), (21677453537699, 21677453537702), (21816542451773, 21816542451776), (21955892664449, 21955892664452),
  (22095503491567, 22095503491570), (22235374253808, 22235374253811), (22375504276636, 22375504276639), (22515892890248, 22515892890251),
  (22656539429515, 22656539429518), (22797443233931, 22797443233934), (22938603647563, 22938603647566), (23080020018997, 23080020019000),
  (23221691701286, 23221691701289), (23363618051905, 23363618051908), (23505798432697, 23505798432700), (23648232209829, 23648232209832),
  (23790918753741, 23790918753744), (23933857439101, 23933857439104), (24077047644757, 24077047644760), (24220488753694, 24220488753697),
  (24364180152990, 24364180152993), (24508121233767, 24508121233770), (24652311391153, 24652311391156), (24796750024236, 24796750024239),
  (24941436536023, 24941436536026), (25086370333397, 25086370333400), (25231550827080, 25231550827083), (25376977431589, 25376977431592),
  (25522649565195, 25522649565198), (25668566649889, 25668566649892), (25814728111340, 25814728111343), (25961133378857, 25961133378860),
  (26107781885352, 26107781885355), (26254673067302, 26254673067305), (26401806364716, 26401806364719), (26549181221096, 26549181221099),
  (26696797083399, 26696797083402)
]

def supportGridAdverse375BLower330B1Span2N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B1Span2N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B1Span2N128 : supportGridAdverse375BLower330B1Span2N128.Valid (17/12:ℚ) (17/12:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (67/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2298713939301/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1582397958219/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12298713939301/10000000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12298713939301/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(67/20:ℚ)) ⟨12298713939301, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (173513898719/125000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(173513898719/125000000000:ℚ)) (y:=(3:ℚ)) (p:=(67/20:ℚ)) ⟨173513898719, 125000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (67/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(7609/6250:ℚ),(273273/125000:ℚ),(720403/1000000:ℚ),(2298713939301/10000000000000:ℚ),(1582397958219/10000000000000:ℚ)⟩
private def cap_Hlawka330_advB1Span2Cap64p78_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_0_0_valid : cap_Hlawka330_advB1Span2Cap64p78_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(354013/6250000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_0_1_valid : cap_Hlawka330_advB1Span2Cap64p78_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(1125603/20000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_0_2_valid : cap_Hlawka330_advB1Span2Cap64p78_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_0_3_valid : cap_Hlawka330_advB1Span2Cap64p78_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_0_4_valid : cap_Hlawka330_advB1Span2Cap64p78_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_0_5_valid : cap_Hlawka330_advB1Span2Cap64p78_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p78_0 : ChartReplay 128 32 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 675413651046767468157013318498259351707838020807720506014304910142154012742025672671534956682480323859559403229142213955709081759418455055066396810766938826549243113775656929905370637085818556120102588995042016164627859399666452028379299181320130563550523780823730732749785234608532767759626246283590661569832942017405102230679292269327654757687076590919687465788482828807047298528154367038884511580768008841885935440545186148412484912420137748695533889098282961876801698626542995481535421255945311348262327167409176631804784423326039821357225312132965412906823738040155989092739404630930276225781473353325811620231867012269262356229291665202417754681111115489344812996200787049052922109527702210922638293444400989785723019473243563267885357468180659664522271400855690186504960962483720594143353731273885050031412252981991803691 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p78_0_0,cap_Hlawka330_advB1Span2Cap64p78_0_1,cap_Hlawka330_advB1Span2Cap64p78_0_2,cap_Hlawka330_advB1Span2Cap64p78_0_3,cap_Hlawka330_advB1Span2Cap64p78_0_4,cap_Hlawka330_advB1Span2Cap64p78_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p78_0_0 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 3736261282803927354679103393759309205141587687155981611198852042524993070823265082665657327137745311192588677724035515365962909638014992034769174400252631137536889413405828113780918918752489689978078242792191913005730105198141367768038840875950336 (-1075825771102823348727/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_0_1 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 3667342456817015168598799342740105538551556459447572862489605593010968642991818654343512524481311252779817751453212610746355768757437906532911594528732061831943856499450615937400359999840823061529102821809085657153978256910954955468449642517147776 (-1055981171874884841/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_0_2 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 3412490007502817278548377563832636501322814546641743956527053378476732440044477576018624873108307515587140457192025285626719541849166886113118373171913647257426966753517088936133190396045699810824582732669596831235100669010971260286725196924391552 (-982598509594474209/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_0_3 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 3159881501326872048735861184905737325549558492771085004417369868753121135516275860151562193909703534033348467742406636740898102677485477977334148472542004783899308856630575870090544860793210792137613537030324247019156474972553678606352244729041026 (-113732744350419243/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_0_4 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 3365434220353955256691650296494919576061594913002388140456496382916104146818558907172844864531546291927446631446047226398071729531082831040600951178563230489698777925100726114564364325105266688289882991912008646051898042303115643312167452680528000 (-969049166144998641/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_0_5 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 3172024346313116675474523645266866511995925751078765221297994485678162034617396682576953608578174464247458536420929327302647167252303642570091931487913253123224439834682616679613516965180432330565460435709590691126058490675331289405192173923766402 (-456679187971864377/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_0_6 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 3613665669946410904079992061631762871861742706337127975570777673688640801587349936126288237370642287284667210019617058714457537199247081653002338174806742395864777325767997164549911386835947806933557829218063222555882666776981007668707597164228738 (-1040525368418869419/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_0_7 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 3607138152661385718355046621726761329336376715377143723947020285961175348704853224213001377230010514861223250674882373014801941090157914187996684231010927372633414658659271569893100978921536079721256668779988652990401589954978634990497475378507910 (-41545833917960151/10000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p78_0 : ChartTree 32 6 :=
  .split 1 true
    (.split 1 false
      (.split 2 true
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.leaf leaf_Hlawka330_advB1Span2Cap64p78_0_0)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p78_0_1))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p78_0_2))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p78_0_3))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p78_0_4))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p78_0_5))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p78_0_6))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p78_0_7)

private theorem support_Hlawka330_advB1Span2Cap64p78_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p78_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p78_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p78_0_0.Valid model_Hlawka330_advB1Span2Cap64p78_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p78_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p78_0_1.Valid model_Hlawka330_advB1Span2Cap64p78_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p78_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p78_0_2.Valid model_Hlawka330_advB1Span2Cap64p78_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p78_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p78_0_3.Valid model_Hlawka330_advB1Span2Cap64p78_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p78_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p78_0_4.Valid model_Hlawka330_advB1Span2Cap64p78_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p78_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p78_0_5.Valid model_Hlawka330_advB1Span2Cap64p78_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p78_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_0_6_valid : leaf_Hlawka330_advB1Span2Cap64p78_0_6.Valid model_Hlawka330_advB1Span2Cap64p78_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p78_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_0_7_valid : leaf_Hlawka330_advB1Span2Cap64p78_0_7.Valid model_Hlawka330_advB1Span2Cap64p78_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p78_0_7 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p78_0 : tree_Hlawka330_advB1Span2Cap64p78_0.Valid model_Hlawka330_advB1Span2Cap64p78_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p78_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p78_0_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_0_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_0_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_0_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_0_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_0_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_0_7_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p78_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p78_0.orders model_Hlawka330_advB1Span2Cap64p78_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p78_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p78_0.orders model_Hlawka330_advB1Span2Cap64p78_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p78_0.orders model_Hlawka330_advB1Span2Cap64p78_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p78_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p78_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p78_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p78_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p78_0.signs i (model_Hlawka330_advB1Span2Cap64p78_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p78_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p78_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p78_0 valid_Hlawka330_advB1Span2Cap64p78_0
private def cap_Hlawka330_advB1Span2Cap64p78_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_1_0_valid : cap_Hlawka330_advB1Span2Cap64p78_1_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_1_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_1_2_valid : cap_Hlawka330_advB1Span2Cap64p78_1_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_1_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_1_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(5091907/50000000:ℚ),(568489/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_1_3_valid : cap_Hlawka330_advB1Span2Cap64p78_1_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_1_3) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_1_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(5091907/50000000:ℚ),(1125603/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_1_4_valid : cap_Hlawka330_advB1Span2Cap64p78_1_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_1_4) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_1_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_1_7_valid : cap_Hlawka330_advB1Span2Cap64p78_1_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_1_7) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_1_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_1_8_valid : cap_Hlawka330_advB1Span2Cap64p78_1_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_1_8) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p78_1 : ChartReplay 128 39 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 19981459410273866172372511000767868089638588038087974984859816937756968775779699104206653475135566249404049768454753859764462713614804027511143897994270521532505539352247932925798133696617438962946570480007938973977180320991521669491206405675892437187555979896882629620637957348436137544388649172724544444500437048154208628596393750771504010889498034239387934201826751053379699146086079599621887226618832619351784708748634834288615608197152634091344328915544699913604347035347573076324690022792314767449603551594530438652636818596906057856399377146898692744952345581584346248962381302488193801997662885157067987944689868259422383075333409754280095126326476900968658094500330475968979470204927289107934811139758772784389061885810294656113379770994203469240392633546845183807021188005967207724480269375245459558035402291801700071977843817325146229306160841384344453859307125298394639572464906266525594034317043706999800491667039914807015649306939036513417964378349047104157562221201149946679557486587984937909941 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p78_1_0,cap_Hlawka330_advB1Span2Cap64p78_0_0,cap_Hlawka330_advB1Span2Cap64p78_1_2,cap_Hlawka330_advB1Span2Cap64p78_1_3,cap_Hlawka330_advB1Span2Cap64p78_1_4,cap_Hlawka330_advB1Span2Cap64p78_0_1,cap_Hlawka330_advB1Span2Cap64p78_0_2,cap_Hlawka330_advB1Span2Cap64p78_1_7,cap_Hlawka330_advB1Span2Cap64p78_1_8,cap_Hlawka330_advB1Span2Cap64p78_0_3,cap_Hlawka330_advB1Span2Cap64p78_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p78_1_0 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3735043198058014378360284146599950375025584025615219787614416596415345993145384626960606311534223930165341596415936322504987204736233948600345109604291516251895331582684064287761983041842180141336056904804193047453182633568207149504870872856920320 (-268868767294232103/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_1_1 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3715743020986014877220852315451464341207612134234128373037070564588473904252563490881532450816140622707877417857514538353309448844244231908354676624879907518134847432747060647862597511973590753337147993670822342614099211743267172004389852579102976 (-213983544753181431/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_1_2 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3620147891617768433406119266413994212527807618433961408994377518615300018140174066672520124751908911035506281977838297709417184934011962736465731366970112777941242065402728731914101487272493934374127432447759488378603818358806482912245614553620608 (-1042391885970157887/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_1_3 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3683558156275180112326248519087437862922130178787810858352475895023469823929781296240231334835085604929949061828460379625156733689631222246403683441653173068719767704191129711485204906472869002252173413812116813008432214247270913149810035726483713 (-530325178835483181/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_1_4 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3103274252347673875243166241198574612794177764965046915499631236998083829467967391714967010681767657323135535931242739923188876507276852486076615750266922922970100251917517806442243681922662327613169718357256302586109977674462434493473789720690816 (-111695294680474983/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_1_5 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3382465397139716292308158225496122397030015083581967883550554506301733323996368270543325450818010281488141438188716918346885490558345983260349454884747930780988306640323716133347009124444507721781387308997616823894981088492987520802036217335865474 (-486976589016281517/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_1_6 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3474402313136656431455305049567842975619467209848733749038722264653679999843329332017202390068738105774836932456869573463006688490215692131362027098606862406222897127960603418858229448435363200878124144589631873867321983270906833769299809539874946 (-500212824364482897/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_1_7 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3555573433315466010729399748972510634211348265805842637008861095637352006677131442847292538311827925352310418151057733289784277768878549933299549414114851825896591082838670078015976748530309233515895962069276960500157979590168695855426303454826624 (-1023798210535112907/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_1_8 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3694724189240870907611633834457983894937166483252861606481456882060545433564435130523414686455564074778105713650172004481226145500454239561132864598895850342056591002499851956267107339394740756381843487725522978660797986096422952181784589155319942 (-1063865513925159099/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_1_9 : ReplayLeaf 39 11 := (decodeReplayLeaf 16 3703051184827106025899387246060465875048665530052137262475608600712521424183880265836171676454483219755367806749446514703114458174696072317372236623783765232621888623533371705397605672705809269608036188364780385453087315783874821096209709336436874 (-1066263224535474201/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p78_1 : ChartTree 39 11 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 0 true
          (.split 1 false
            (.split 1 true
              (.split 2 true
                (.split 0 false
                  (.split 2 false
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p78_1_0)
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p78_1_1))
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p78_1_2))
                (.leaf leaf_Hlawka330_advB1Span2Cap64p78_1_3))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p78_1_4))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p78_1_5))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p78_1_6))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p78_1_7))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p78_1_8))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p78_1_9)

private theorem support_Hlawka330_advB1Span2Cap64p78_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p78_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p78_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p78_1_0.Valid model_Hlawka330_advB1Span2Cap64p78_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p78_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_1_1_valid : leaf_Hlawka330_advB1Span2Cap64p78_1_1.Valid model_Hlawka330_advB1Span2Cap64p78_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p78_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_1_2_valid : leaf_Hlawka330_advB1Span2Cap64p78_1_2.Valid model_Hlawka330_advB1Span2Cap64p78_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p78_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_1_3_valid : leaf_Hlawka330_advB1Span2Cap64p78_1_3.Valid model_Hlawka330_advB1Span2Cap64p78_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p78_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_1_4_valid : leaf_Hlawka330_advB1Span2Cap64p78_1_4.Valid model_Hlawka330_advB1Span2Cap64p78_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p78_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_1_5_valid : leaf_Hlawka330_advB1Span2Cap64p78_1_5.Valid model_Hlawka330_advB1Span2Cap64p78_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p78_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_1_6_valid : leaf_Hlawka330_advB1Span2Cap64p78_1_6.Valid model_Hlawka330_advB1Span2Cap64p78_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p78_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_1_7_valid : leaf_Hlawka330_advB1Span2Cap64p78_1_7.Valid model_Hlawka330_advB1Span2Cap64p78_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p78_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_1_8_valid : leaf_Hlawka330_advB1Span2Cap64p78_1_8.Valid model_Hlawka330_advB1Span2Cap64p78_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p78_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_1_9_valid : leaf_Hlawka330_advB1Span2Cap64p78_1_9.Valid model_Hlawka330_advB1Span2Cap64p78_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p78_1_9 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p78_1 : tree_Hlawka330_advB1Span2Cap64p78_1.Valid model_Hlawka330_advB1Span2Cap64p78_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p78_1_0_valid,leaf_Hlawka330_advB1Span2Cap64p78_1_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_1_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_1_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_1_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_1_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_1_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_1_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_1_8_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_1_9_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p78_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p78_1.orders model_Hlawka330_advB1Span2Cap64p78_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p78_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p78_1.orders model_Hlawka330_advB1Span2Cap64p78_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p78_1.orders model_Hlawka330_advB1Span2Cap64p78_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p78_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p78_1_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_1_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_1_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_1_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_1_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_1_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_4_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p78_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p78_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p78_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p78_1.signs i (model_Hlawka330_advB1Span2Cap64p78_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p78_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p78_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p78_1 valid_Hlawka330_advB1Span2Cap64p78_1

private def model_Hlawka330_advB1Span2Cap64p78_2 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 43827895343863751459433982624110601710657614787311937591771348338123184162095691278026266278085347761199013290500567096307930072715977778775712748952622367 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p78_2_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3735767146468747358036439723220366493162493501740523733574008106371742689290857588787363727862614661490976802496759177767894210820869432340405953561398688835190189618251304827330732462960972122376210875667121527188177569112070427056704299352936503 (-268920874239844098129/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p78_2 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p78_2_0

private theorem support_Hlawka330_advB1Span2Cap64p78_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p78_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p78_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p78_2_0.Valid model_Hlawka330_advB1Span2Cap64p78_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p78_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p78_2 : tree_Hlawka330_advB1Span2Cap64p78_2.Valid model_Hlawka330_advB1Span2Cap64p78_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p78_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p78_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p78_2.orders model_Hlawka330_advB1Span2Cap64p78_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p78_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p78_2.orders model_Hlawka330_advB1Span2Cap64p78_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p78_2.orders model_Hlawka330_advB1Span2Cap64p78_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p78_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p78_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p78_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p78_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p78_2.signs i (model_Hlawka330_advB1Span2Cap64p78_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p78_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p78_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p78_2 valid_Hlawka330_advB1Span2Cap64p78_2
private def cap_Hlawka330_advB1Span2Cap64p78_3_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_3_0_valid : cap_Hlawka330_advB1Span2Cap64p78_3_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_3_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p78_3 : ChartReplay 128 12 3 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 27613677141524744356022817061437627473123510638008925433191559810786916635231671599902204870547878175928256874739109494649708577380836825976491576087424083777125324323119538744783542954791483415104618003058046896737121560486361293173267992625868813613158982659246679787886535923718103956028516813601203136420021 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p78_3_0,cap_Hlawka330_advB1Span2Cap64p78_1_8,cap_Hlawka330_advB1Span2Cap64p78_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p78_3_0 : ReplayLeaf 12 3 := (decodeReplayLeaf 16 3737236948759501114736429801461439665046438774813011102449203998652010676877872445284261033815586139058650824274536436351441277220010159322003312327188668983063095727439100124167934196573118183967061342053106913956690764316933951944355201061224704 (-1076106717384422271/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_3_1 : ReplayLeaf 12 3 := (decodeReplayLeaf 16 3539762919921822311575862022148784067633268774706531739077606604203228540294176671945688241714829001174942215669076319481359376798081677126249418088619775813666298329287621776159783130180009265726607659303087412442815907387974151164441975982596224 (-50962285052525877/12500000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p78_3 : ChartTree 12 3 :=
  .split 0 false
    (.leaf leaf_Hlawka330_advB1Span2Cap64p78_3_0)
    (.leaf leaf_Hlawka330_advB1Span2Cap64p78_3_1)

private theorem support_Hlawka330_advB1Span2Cap64p78_3 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p78_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p78_3_0_valid : leaf_Hlawka330_advB1Span2Cap64p78_3_0.Valid model_Hlawka330_advB1Span2Cap64p78_3 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p78_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_3_1_valid : leaf_Hlawka330_advB1Span2Cap64p78_3_1.Valid model_Hlawka330_advB1Span2Cap64p78_3 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p78_3_1 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p78_3 : tree_Hlawka330_advB1Span2Cap64p78_3.Valid model_Hlawka330_advB1Span2Cap64p78_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB1Span2Cap64p78_3_0_valid,leaf_Hlawka330_advB1Span2Cap64p78_3_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p78_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p78_3.orders model_Hlawka330_advB1Span2Cap64p78_3.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p78_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p78_3.orders model_Hlawka330_advB1Span2Cap64p78_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p78_3.orders model_Hlawka330_advB1Span2Cap64p78_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p78_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p78_3_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_1_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p78_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p78_3.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p78_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p78_3.signs i (model_Hlawka330_advB1Span2Cap64p78_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p78_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p78_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p78_3 valid_Hlawka330_advB1Span2Cap64p78_3
private def cap_Hlawka330_advB1Span2Cap64p78_4_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_4_6_valid : cap_Hlawka330_advB1Span2Cap64p78_4_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_4_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p78_4 : ChartReplay 128 40 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1951319786923772615467304960728243799714821263120108595440059167593296873886172584433283092748201250366767887350181322889332018809545529548642184411016043729708818792275259187886058397812851280060229360261688959820364636952884903284006242126768486049983359021276949822646438790387891498525821430885263219154665894684322953926921062822684969819056077989749531190255756661007417933441117114029897526372760508075444399509153861573079024180360744871590666533246360832809076899083661385518128998607117975023674916575308044302657461529144103164550120537712262769988646884027093009213153744477111072115124292516223214036834952142577633882090073338225253032187426571221241822951807775169474030318325657556491114028006366844018364117612342340590688073958584750829216020201276574387794320848741425396296580408231129844868038908907554734283085562325452491242606149227236429135651374384358322235395605846222055648378242839069811096749940793731394026212992255640527381633197889271151442254602627613252079078721418524409480707410757686829970982144911 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p78_0_0,cap_Hlawka330_advB1Span2Cap64p78_0_1,cap_Hlawka330_advB1Span2Cap64p78_1_2,cap_Hlawka330_advB1Span2Cap64p78_1_3,cap_Hlawka330_advB1Span2Cap64p78_0_2,cap_Hlawka330_advB1Span2Cap64p78_0_3,cap_Hlawka330_advB1Span2Cap64p78_4_6,cap_Hlawka330_advB1Span2Cap64p78_0_4,cap_Hlawka330_advB1Span2Cap64p78_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p78_4_0 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3736267325692007169410146336224172345834547204225843353052564304023793256429537356989150976508064083577560486814253138511151251926246052175252294068211963923289490049510339382126171985075419479239447846308040378969658082535813125548601552561524864 (-1075827507045701697/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_4_1 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3696662575827122670636675243465212552296632722664015443359321264500128590405618999966133732490517795747525665101314620669617020263361503463680702001172733312824642893770268910100777045609706058002157230249878367588461500102757902900872230944694400 (-1064423654836789407/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_4_2 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3600179636802843038814637885839637958297361501973543936902971344467955723760066800479492754664537715669416047433363718951034956177361607767857206580177916413707297312133167692870286312066501122808910183935205828425691685471901916803422537070936192 (-8293137549971301/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_4_3 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3575579560368614767490748280916985371730253524454381188874550418421622465986954100045158211839213588748806612527826681554692711261666497471424503769167402964966649980512510541697284487144079751562918470913007351943739391387475325532403702903967874 (-1029558802180035453/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_4_4 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3472226144113849985165532463195284594390387460650178285831133587265276312301065238660165676000747956531387641758459292354356979321324659350276312804739471505568122047719991951944831969418420463604787150160307498343830722790510300905755455561588864 (-999799033025421243/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_4_5 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3621247957717604813151244574901518435951360814907980861360215171178555363138367039236890430197980258502522401798143882955697074146428388047032621358580395333719449290660865123431997256576432182979857250719266970112083204662152277009249414121377922 (-208541727548959821/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_4_6 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3713609699165326806816371554063587633120565930270895703788770509701810295726823354886718388903998947263657676738312930869398346556587933092798814396520061656402531254419962908181648084197541186439559465174326902948037197534161104990406964490051714 (-267325859178430641/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_4_7 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3234221605376235466135749289592013333180497567508349214978966067429771773639903472762913157011697832085976780734092074262335575131186779026162674157766149495973538544541974268375806077041492703040739684874969168163700627680897736983812463314636930 (-465633793166954553/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_4_8 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3491373165229344325886563461994069971411801271107390558810991003188924721618144114749783296028877273998675216391313455371580128114131974549925288706841073781704277316878355427349113272306505167986669043599300176358307344463392701934768176623698050 (-40212490106083851/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_4_9 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3575001110116562829974397497519257981441244525677144039519365706868433517744170409724117836525513964447528700230132248896846594808900042580374823742736997397450775107836930084481567313552822613948420614541094514438245644413566184182428418055843970 (-1043905007393572629/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p78_4 : ChartTree 40 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 2 false
            (.split 0 false
              (.split 2 true
                (.split 1 true
                  (.split 2 false
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p78_4_0)
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p78_4_1))
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p78_4_2))
                (.leaf leaf_Hlawka330_advB1Span2Cap64p78_4_3))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p78_4_4))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p78_4_5))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p78_4_6))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p78_4_7))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p78_4_8))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p78_4_9)

private theorem support_Hlawka330_advB1Span2Cap64p78_4 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p78_4.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p78_4_0_valid : leaf_Hlawka330_advB1Span2Cap64p78_4_0.Valid model_Hlawka330_advB1Span2Cap64p78_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p78_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_4_1_valid : leaf_Hlawka330_advB1Span2Cap64p78_4_1.Valid model_Hlawka330_advB1Span2Cap64p78_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p78_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_4_2_valid : leaf_Hlawka330_advB1Span2Cap64p78_4_2.Valid model_Hlawka330_advB1Span2Cap64p78_4 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_4) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p78_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_4_3_valid : leaf_Hlawka330_advB1Span2Cap64p78_4_3.Valid model_Hlawka330_advB1Span2Cap64p78_4 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p78_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_4_4_valid : leaf_Hlawka330_advB1Span2Cap64p78_4_4.Valid model_Hlawka330_advB1Span2Cap64p78_4 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p78_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_4_5_valid : leaf_Hlawka330_advB1Span2Cap64p78_4_5.Valid model_Hlawka330_advB1Span2Cap64p78_4 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p78_4_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_4_6_valid : leaf_Hlawka330_advB1Span2Cap64p78_4_6.Valid model_Hlawka330_advB1Span2Cap64p78_4 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p78_4_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_4_7_valid : leaf_Hlawka330_advB1Span2Cap64p78_4_7.Valid model_Hlawka330_advB1Span2Cap64p78_4 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p78_4_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_4_8_valid : leaf_Hlawka330_advB1Span2Cap64p78_4_8.Valid model_Hlawka330_advB1Span2Cap64p78_4 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p78_4_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_4_9_valid : leaf_Hlawka330_advB1Span2Cap64p78_4_9.Valid model_Hlawka330_advB1Span2Cap64p78_4 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_4) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p78_4_9 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p78_4 : tree_Hlawka330_advB1Span2Cap64p78_4.Valid model_Hlawka330_advB1Span2Cap64p78_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p78_4_0_valid,leaf_Hlawka330_advB1Span2Cap64p78_4_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_4_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_4_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_4_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_4_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_4_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_4_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_4_8_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_4_9_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p78_4 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p78_4.orders model_Hlawka330_advB1Span2Cap64p78_4.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p78_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p78_4.orders model_Hlawka330_advB1Span2Cap64p78_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p78_4.orders model_Hlawka330_advB1Span2Cap64p78_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p78_4.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_1_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_1_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_4_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p78_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p78_4.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p78_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p78_4.signs i (model_Hlawka330_advB1Span2Cap64p78_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p78_4 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p78_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p78_4 valid_Hlawka330_advB1Span2Cap64p78_4
private def cap_Hlawka330_advB1Span2Cap64p78_5_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(225191/100000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_5_1_valid : cap_Hlawka330_advB1Span2Cap64p78_5_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_5_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_5_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(1032007/50000000:ℚ),(112521/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_5_2_valid : cap_Hlawka330_advB1Span2Cap64p78_5_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_5_2) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_5_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_5_3_valid : cap_Hlawka330_advB1Span2Cap64p78_5_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_5_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_5_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(112521/50000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_5_4_valid : cap_Hlawka330_advB1Span2Cap64p78_5_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_5_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_5_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1143849/100000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_5_5_valid : cap_Hlawka330_advB1Span2Cap64p78_5_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_5_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_5_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(225191/100000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_5_6_valid : cap_Hlawka330_advB1Span2Cap64p78_5_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_5_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_5_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1032007/50000000:ℚ),(1143849/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_5_8_valid : cap_Hlawka330_advB1Span2Cap64p78_5_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_5_8) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_5_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(568489/50000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_5_9_valid : cap_Hlawka330_advB1Span2Cap64p78_5_9.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_5_9) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p78_5_19 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p78_5_19_valid : cap_Hlawka330_advB1Span2Cap64p78_5_19.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p78_5_19) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p78_5 : ChartReplay 128 80 20 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 4448900541103660211580239673023748824313215442271658541382218629640296325409694126284877467384737534157407299396659999083446174847175516733392455403911577393414057560834550271796229126415257613733906235359614200502741524522644731434112690126734597825750497734875430966147699976613904061481241992505571563113052142891516911755408676717731638054785145103557106503247009202475011990458349718645549337776599456947634637815690528130678113090834611254593925709085018677254080702648094029425671629139562913160849783255912670742554987592611123071912939389239323908131019439290438086448951048100916042370804596937737218069881886737645400690110806791262363636418611298285598044688796943323749512875226860397981481672694217108157002891030108226860025091244010234209952761871103427314421789158060020549398601344959081039087341566867914318419568838396210645435298237751345267167096249671128706678698544911542961096035023506454204237930827147984982096809950407934088545327893084348531871049167468046098711818382231283725799698662597561039832271627772445363547015194885773227505772184858722565976552732990707459277754733644781665264961756294578922803517824986829063806351233096666108161983627082255982901735261358114327727489568269368593675833796813666611198669201924948262301040459416261399573032486226087990122070044541644514065068593773778654426274435503853618942461697380652423705790261345505935304226892602156012711031264149814342611504049775561835383121421964438512520470074445815442676906225748022711917744089642978358224689305036764401502920384717464292616404479780926088970289901597257521352086261497362863466964159977949046451982459316379661651898364944404790347632076561822582441866545520400947670794498528733115455856128203178536551975977208871718450392370762712723136204550893090419637293081586193959612421850143549070214325882441983234273451413919881061019943594142274004210021859697738236450422875663897723398428249892036849544284871683740212612371943713354130928132512667714617717527869492639116860643766602080927075025913661938168122847754958603133107654467491698729843 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p78_0_0,cap_Hlawka330_advB1Span2Cap64p78_5_1,cap_Hlawka330_advB1Span2Cap64p78_5_2,cap_Hlawka330_advB1Span2Cap64p78_5_3,cap_Hlawka330_advB1Span2Cap64p78_5_4,cap_Hlawka330_advB1Span2Cap64p78_5_5,cap_Hlawka330_advB1Span2Cap64p78_5_6,cap_Hlawka330_advB1Span2Cap64p78_1_2,cap_Hlawka330_advB1Span2Cap64p78_5_8,cap_Hlawka330_advB1Span2Cap64p78_5_9,cap_Hlawka330_advB1Span2Cap64p78_1_3,cap_Hlawka330_advB1Span2Cap64p78_1_0,cap_Hlawka330_advB1Span2Cap64p78_0_2,cap_Hlawka330_advB1Span2Cap64p78_1_4,cap_Hlawka330_advB1Span2Cap64p78_0_3,cap_Hlawka330_advB1Span2Cap64p78_0_4,cap_Hlawka330_advB1Span2Cap64p78_0_5,cap_Hlawka330_advB1Span2Cap64p78_4_6,cap_Hlawka330_advB1Span2Cap64p78_1_7,cap_Hlawka330_advB1Span2Cap64p78_5_19]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p78_5_0 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 3737266616214340385859150227841477221173088553418350824946796310621245244066387438786731793561036935199252831776956940486476550517834298024125854262597021424137300179300391785223962166723139118553527521465094982133852457646855070247931599391801472 (-1076115252310326891/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_5_1 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 3735882247858508099003484710015150937901593396047572130559310311871584711523358390547679189720789828730432811539943084463314556524146627979995920940766174941173096358678919110111155223755355906733243812107935711519854689928620057882346873574047872 (-268929161150327079/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_5_2 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 3732512400064491931421967804672039015739524188159321443948790854084529961012271814988385258136453578335380484995689700358267630474275747005648915435726631559261983774614213610847046051206578714776458119981377589646775624015616488056459242702413954 (-268686585013720819569/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_5_3 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 3706771650364408700411146398381729139771325888759203962749789590715237844994164289558957913990823212425605325643753521445286140028079280213585990865992510058802243740330586449531016574623113703259035990590260114695055506917780668527229228864110720 (-133416810430434483/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_5_4 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 3734565731758916748346676505688026665568587829120244831932187492735974950035115940909223048552012243279637324092192968913129491320644111668609365229518148591223498398476914782980883930132668207226555845645871826529289333552357440463631556611616896 (-268834387771749621/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_5_5 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 3695641822633333486787465552567263818872755720193711564867475249997631312568642983534290807122075595584821828254947434822176769858651318144889963222626487610431393866885421358128757699987240749504293661922522965061580966217697651741882018034278528 (-8313513613407903/1953125000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_5_6 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 3727585232290289466190437819608284296349310443554499589495781805440420517812454731779129083403379774876054473445997145392466400436521535889196313479331340103315137614948450175538369671558407575949983984385351826233594935215296549743706634157019266 (-214665513267469701/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_5_7 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 3644648546914924805412439016890782650521800779582159128584523284547364091108764736723308683872468976407344967239154945385964799892788613044054474448642834131207067219680079348329235695545987937741983702225996949188572169688323779703578455974998144 (-52472332398848457/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_5_8 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 3726270773898276580352986891434242872062850490754940074029185000926317014224200450762552638260352340451346809336881574793147138965086245345086529208825691698038564661176999004105081748116983661847822208507877497701065889519856332184883786992005250 (-134118636476120961/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_5_9 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 3439825923374378758465238212839192965130256147234735813000925914645938793818419123131967105965350115246197663152033113174077663549136206146790041813854769133816889762570362845528758191591864795728993682565642418153855257676899212067406019327225984 (-247617415670639529/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_5_10 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 3070871036211094272157879208366653117046436823522755819474322748132556219118530201808996716500587151498306030714445778831322784517168411051276492418755102627939625818178010715794035390284127063687481077035921532743702766892876721378688262804959362 (-442116056735889411/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_5_11 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 3720878407929655933975846898799119332308996779506391163768797320667743970812208955125301864310472793157346802381465641993373653086843520541116193567800315363401839315450672177603819353205804569689738283550188651066503534358458121655276230230433922 (-2143181132592447826767/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_5_12 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 3736780580474818934207203903653192931511493034914217581121239818929213550393666045019656906488520546908449340901514191222434185282205000391682345541677464516742340174450294139883731076764391577214506639854963531939782283083643489886186197416419458 (-537987651943105101/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_5_13 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 3704215248237340015621752602437412760107906896875881582536060482260683051733508124371751320614503165433565458223025882189060546011430578321187475892355710726282238623659547149092107773005314537417924351221873544048117858919694305651555178850463874 (-1066598387523857991/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_5_14 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 2983850191995590273879764188054290332610337056503272647686500505882023168628763757508111409783919599613426914120413995264549193627619796278617707018191968721069159599904026217820221619818274470962121300726386097013945525123207243593057015798837378 (-1035598329251331211329/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_5_15 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 2053597582219031575164355069577098484413278006576168762718865906967903645877837501035717052489432460705164178355705423866669926717758781393873495966871537794292480141504027201973009101716646759963023839060635084389881750008327918434346862895296642 (-1057270631433684930141/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_5_16 : ReplayLeaf 80 20 := (decodeReplayLeaf 16 3694917822128738908165220379379377073553028463037489921808870694830396673575346885064264475383135187243599243382981246654519639582575051618649431667181361860112207034738495513397942844775785746471953020070624606960259488823347162586384977958633602 (-531960643591891377/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p78_5 : ChartTree 80 20 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 1 false
                    (.split 2 true
                      (.split 2 false
                        (.split 1 true
                          (.split 2 true
                            (.split 1 false
                              (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_0)
                              (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_1))
                            (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_2))
                          (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_3))
                        (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_4))
                      (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_5))
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_6))
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_7))
                (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_8))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_9))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_10))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_11))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_12))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_13)
        (.split 2 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_14)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_15))))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p78_5_16)

private theorem support_Hlawka330_advB1Span2Cap64p78_5 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p78_5.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_0_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_0.Valid model_Hlawka330_advB1Span2Cap64p78_5 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p78_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_1_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_1.Valid model_Hlawka330_advB1Span2Cap64p78_5 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p78_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_2_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_2.Valid model_Hlawka330_advB1Span2Cap64p78_5 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p78_5_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_3_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_3.Valid model_Hlawka330_advB1Span2Cap64p78_5 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p78_5_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_4_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_4.Valid model_Hlawka330_advB1Span2Cap64p78_5 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p78_5_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_5_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_5.Valid model_Hlawka330_advB1Span2Cap64p78_5 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p78_5_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_6_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_6.Valid model_Hlawka330_advB1Span2Cap64p78_5 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p78_5_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_7_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_7.Valid model_Hlawka330_advB1Span2Cap64p78_5 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p78_5_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_8_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_8.Valid model_Hlawka330_advB1Span2Cap64p78_5 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p78_5_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_9_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_9.Valid model_Hlawka330_advB1Span2Cap64p78_5 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p78_5_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_10_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_10.Valid model_Hlawka330_advB1Span2Cap64p78_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p78_5_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_11_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_11.Valid model_Hlawka330_advB1Span2Cap64p78_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p78_5_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_12_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_12.Valid model_Hlawka330_advB1Span2Cap64p78_5 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p78_5_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_13_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_13.Valid model_Hlawka330_advB1Span2Cap64p78_5 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p78_5_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_14_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_14.Valid model_Hlawka330_advB1Span2Cap64p78_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p78_5_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_15_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_15.Valid model_Hlawka330_advB1Span2Cap64p78_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p78_5_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_5_16_valid : leaf_Hlawka330_advB1Span2Cap64p78_5_16.Valid model_Hlawka330_advB1Span2Cap64p78_5 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_5) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p78_5_16 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p78_5 : tree_Hlawka330_advB1Span2Cap64p78_5.Valid model_Hlawka330_advB1Span2Cap64p78_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p78_5_0_valid,leaf_Hlawka330_advB1Span2Cap64p78_5_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_5_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_5_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_5_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_5_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_5_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_5_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_5_8_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_5_9_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_5_10_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_5_11_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_5_12_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p78_5_13_valid,⟨leaf_Hlawka330_advB1Span2Cap64p78_5_14_valid,leaf_Hlawka330_advB1Span2Cap64p78_5_15_valid⟩⟩⟩,leaf_Hlawka330_advB1Span2Cap64p78_5_16_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p78_5 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p78_5.orders model_Hlawka330_advB1Span2Cap64p78_5.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p78_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p78_5.orders model_Hlawka330_advB1Span2Cap64p78_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p78_5.orders model_Hlawka330_advB1Span2Cap64p78_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p78_5.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_5_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_5_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_5_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_5_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_5_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_5_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_1_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_5_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_5_9_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_1_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_1_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_1_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_4_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_1_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_5_19_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p78_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p78_5.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p78_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p78_5.signs i (model_Hlawka330_advB1Span2Cap64p78_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p78_5 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p78_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p78_5 valid_Hlawka330_advB1Span2Cap64p78_5
private def model_Hlawka330_advB1Span2Cap64p78_6 : ChartReplay 128 15 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 4782673574530698859948256660155988714185324750804582412104119832703049637420717301592000642653873187093341883163239624231180960119746522776405061122186386142734258301159951237720594745848707974374064315814910101444175360959862157411719087853723323541987658785577473070330355142408645645811591240919228375874952460789683967022146045005526680331849656912007582927107188231535699118060084987 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p78_0_5,cap_Hlawka330_advB1Span2Cap64p78_0_0,cap_Hlawka330_advB1Span2Cap64p78_0_3,cap_Hlawka330_advB1Span2Cap64p78_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p78_6_0 : ReplayLeaf 15 4 := (decodeReplayLeaf 16 3735338466072120314628168224079178299167592253169578013388263384508216037673595560182959705456003400417286231095303690794554862973596641135916779754767425301425230908118363110430920972420970519241186441085582234783819356030640783870164178298343552 (-1075560062489785287/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_6_1 : ReplayLeaf 15 4 := (decodeReplayLeaf 16 3670292323889485633097916866053026569616668942212874722966195041692053046760468515083399110392536359362360352784547167192491764493000671336077445588322398775113809087568998923331844981490528561307115559461853614121953335813064278281799900149448834 (-528415291135844793/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_6_2 : ReplayLeaf 15 4 := (decodeReplayLeaf 16 3475877507142204586646137775266986862121203468557712875356754561966744063745989196297793544929398679719960123375551916436254880041787878615339164122169067439276051368415312886206481615762348596532108929872248238418114827603504245329478232144601218 (-125106300273372279/31250000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p78_6 : ChartTree 15 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p78_6_0)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p78_6_1))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p78_6_2)

private theorem support_Hlawka330_advB1Span2Cap64p78_6 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p78_6.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p78_6_0_valid : leaf_Hlawka330_advB1Span2Cap64p78_6_0.Valid model_Hlawka330_advB1Span2Cap64p78_6 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_6) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p78_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_6_1_valid : leaf_Hlawka330_advB1Span2Cap64p78_6_1.Valid model_Hlawka330_advB1Span2Cap64p78_6 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_6) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p78_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_6_2_valid : leaf_Hlawka330_advB1Span2Cap64p78_6_2.Valid model_Hlawka330_advB1Span2Cap64p78_6 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_6) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p78_6_2 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p78_6 : tree_Hlawka330_advB1Span2Cap64p78_6.Valid model_Hlawka330_advB1Span2Cap64p78_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB1Span2Cap64p78_6_0_valid,leaf_Hlawka330_advB1Span2Cap64p78_6_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_6_2_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p78_6 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p78_6.orders model_Hlawka330_advB1Span2Cap64p78_6.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p78_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p78_6.orders model_Hlawka330_advB1Span2Cap64p78_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p78_6.orders model_Hlawka330_advB1Span2Cap64p78_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p78_6.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_4_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p78_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p78_6.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p78_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p78_6.signs i (model_Hlawka330_advB1Span2Cap64p78_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p78_6 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p78_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p78_6 valid_Hlawka330_advB1Span2Cap64p78_6
private def model_Hlawka330_advB1Span2Cap64p78_7 : ChartReplay 128 30 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 83287230171839201216228604271584092835812963903914981663288003352915848566633156200874917006733037075712509327585197345212933593753180112464170935836277389158815673766097806278323936346648398946060820807936767209431639503671171316259058256326547705208186943267078707512760964526719342342295749513847152762396383245019356003282624684547461948739271449591690881835664807428119149030212137210371484807441930351141818918367612387315680739159838145550434574182479125350190483195475479265873690014311960432686236671269360510425181238935667339637736702938248065876773034507844825792325214978440572873757991636193525173967210197931198574458114194715880675130982775064543686443773170797061514287623594440709063594424081145412239429309348385573511807103489989673536288564990750775919177 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p78_0_0,cap_Hlawka330_advB1Span2Cap64p78_3_0,cap_Hlawka330_advB1Span2Cap64p78_0_3,cap_Hlawka330_advB1Span2Cap64p78_0_4,cap_Hlawka330_advB1Span2Cap64p78_1_8,cap_Hlawka330_advB1Span2Cap64p78_5_19]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p78_7_0 : ReplayLeaf 30 6 := (decodeReplayLeaf 16 3736142977641606658185507758180390462170422704448925369131997186464722424300244349125162025868438810895365435776222860304025883212945840154855613633354219760523565557674052385144942801721763554857350811354661310271222699364469630789449000129544320 (-537895851927740577/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_7_1 : ReplayLeaf 30 6 := (decodeReplayLeaf 16 3633935209616590515462217416043290418240765650897325078434263996686400837935672607786806942985260479279137907770845034205755610462291441971246143819378035169735895271453675869009784453190407085364629919219949110842081348473055731718005683944157312 (-65397614208983373/15625000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_7_2 : ReplayLeaf 30 6 := (decodeReplayLeaf 16 3665535633281155516442153517558268792847814711223689328226543117136298752897821027413984598210439024202327868319832901128409040272927122779481233847476195636470897130632214875851124142069336587704405144341283460024963386873129890552372057930756226 (-263865226158134010033/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_7_3 : ReplayLeaf 30 6 := (decodeReplayLeaf 16 3601884095898384457812526806508474197091159162483706042374935179487966958013913650581066233941851189600466896996958262184191807130785818221308886751135829882292566747673498472031106964797541772630122486829201218876130618459712141727690340396912768 (-414853186600125941967/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_7_4 : ReplayLeaf 30 6 := (decodeReplayLeaf 16 3538644490735363541530001220084472225192211377204505377411320172995813107164706667712478236833089387743969632941170648990531481770574673839226762061286135679837543999486598010402857528790858717300285664724239470861129068727193568478203772946673792 (-509461819207965699/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p78_7_5 : ReplayLeaf 30 6 := (decodeReplayLeaf 16 2802043105865796805211411363592441734848462650114088541251731702599389850992911096457381457479482526846909911519888097265490607187160892672603217193940666080149006037018355408481144133780726640584604962912001424511162523618064723887859026911240320 (-423752958634093078713/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p78_7 : ChartTree 30 6 :=
  .split 2 false
    (.split 1 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p78_7_0)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p78_7_1))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p78_7_2))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p78_7_3)
      (.split 2 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p78_7_4)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p78_7_5)))

private theorem support_Hlawka330_advB1Span2Cap64p78_7 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p78_7.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p78_7_0_valid : leaf_Hlawka330_advB1Span2Cap64p78_7_0.Valid model_Hlawka330_advB1Span2Cap64p78_7 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p78_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_7_1_valid : leaf_Hlawka330_advB1Span2Cap64p78_7_1.Valid model_Hlawka330_advB1Span2Cap64p78_7 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p78_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_7_2_valid : leaf_Hlawka330_advB1Span2Cap64p78_7_2.Valid model_Hlawka330_advB1Span2Cap64p78_7 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_7) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p78_7_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_7_3_valid : leaf_Hlawka330_advB1Span2Cap64p78_7_3.Valid model_Hlawka330_advB1Span2Cap64p78_7 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_7) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p78_7_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_7_4_valid : leaf_Hlawka330_advB1Span2Cap64p78_7_4.Valid model_Hlawka330_advB1Span2Cap64p78_7 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p78_7_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p78_7_5_valid : leaf_Hlawka330_advB1Span2Cap64p78_7_5.Valid model_Hlawka330_advB1Span2Cap64p78_7 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p78_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p78_7_5 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p78_7 : tree_Hlawka330_advB1Span2Cap64p78_7.Valid model_Hlawka330_advB1Span2Cap64p78_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p78_7_0_valid,leaf_Hlawka330_advB1Span2Cap64p78_7_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p78_7_2_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p78_7_3_valid,⟨leaf_Hlawka330_advB1Span2Cap64p78_7_4_valid,leaf_Hlawka330_advB1Span2Cap64p78_7_5_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p78_7 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p78_7.orders model_Hlawka330_advB1Span2Cap64p78_7.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p78_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p78_7.orders model_Hlawka330_advB1Span2Cap64p78_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p78_7.orders model_Hlawka330_advB1Span2Cap64p78_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p78_7.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_3_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_1_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p78_5_19_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p78_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p78_7.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p78_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p78_7.signs i (model_Hlawka330_advB1Span2Cap64p78_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p78_7 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p78_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p78_7 valid_Hlawka330_advB1Span2Cap64p78_7
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 8) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p78_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p78_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p78_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p78_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p78_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p78_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p78_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p78_7 p ha hb X h

#print axioms solution
