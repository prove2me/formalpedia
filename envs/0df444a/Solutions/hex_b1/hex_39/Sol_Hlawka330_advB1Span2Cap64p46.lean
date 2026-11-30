-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p46
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:18:58.720974+00:00
-- url     : https://prove2.me/submissions/cd04ed4f-871a-4cd1-a2ea-eedb8dd70f6b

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
private def cap_Hlawka330_advB1Span2Cap64p46_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p46_0_0_valid : cap_Hlawka330_advB1Span2Cap64p46_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p46_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p46_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p46_0_1_valid : cap_Hlawka330_advB1Span2Cap64p46_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p46_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p46_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p46_0_2_valid : cap_Hlawka330_advB1Span2Cap64p46_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p46_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p46_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p46_0_3_valid : cap_Hlawka330_advB1Span2Cap64p46_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p46_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p46_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p46_0_4_valid : cap_Hlawka330_advB1Span2Cap64p46_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p46_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p46_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p46_0_5_valid : cap_Hlawka330_advB1Span2Cap64p46_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p46_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p46_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p46_0_6_valid : cap_Hlawka330_advB1Span2Cap64p46_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p46_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p46_0 : ChartReplay 128 30 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 219752402067855278509032656240419809890787177762816542582030992677403485918850487300824189086520836097210134512984791531178061862833280920390374451668935835334937890944358778916304392344098660479003328685042078756454680951472438540477815942172271599950920611853589806711378014956390782224868756041796407049279873346944334248736634024586213415298293732468548485491826356833852553344463700841419581445071332781472690367577042349990879516847115973722342736988686027223363195688255680455679070639959576236650526538759037011952419440631994040510428841833138568516538817989672455719879152330179286298770657750985203775222871267199891557393083787484400053216339279230153349094666870099961200961688821164398577242676390763421697115464219517639026481156811256396448787026591422902147133 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p46_0_0,cap_Hlawka330_advB1Span2Cap64p46_0_1,cap_Hlawka330_advB1Span2Cap64p46_0_2,cap_Hlawka330_advB1Span2Cap64p46_0_3,cap_Hlawka330_advB1Span2Cap64p46_0_4,cap_Hlawka330_advB1Span2Cap64p46_0_5,cap_Hlawka330_advB1Span2Cap64p46_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p46_0_0 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 657365995208589998526478554556846597429267977423779301512645029945732582561541374451794273330757079064419818180414852860522435057024847392614157143970840672188216699956398160288358188056140709233546948688611851460320524655943718739776849108254850 (-32782969918399324059/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_0_1 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 1446977678068649909040912840749649978249118034960850480614143223291822717519996979724716236923660296062808695739083992506654158819514446312500315506297354485645630362596970609818467339804038041130558240173646340044660752997616512945762931933511810 (-1024248519488880089427/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_0_2 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3542160930659178303549012902255908298301039602626194975354014563111222605502797212588275561896502296712153539373890708906410872253600343308276048217417062112090769243199888854241604271073663088564406427898820254624739383623336703026850307387617410 (-521851311519470903769/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_0_3 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3497011075620070420211522666593030054916452923049637947964139950374354854653214904586734548684273824443971359837981388290512966184947816387594852853642964846232685542928240763147303490181328535263625345266273725663273471615453686523244411148226690 (-1006935647464092993/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_0_4 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3351637473365973438167033281874674975244417856816793391863770857906392657557217160494055043721497018729705364941171376573912402605536748027790049683762146547608242767576885315126565870324473128866220895178869639340496528877278850386661322474004610 (-5160214264346687367/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_0_5 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3677482501155709160370929337414193818013914517884798527252470580138577720066861247826252103135122661948676893538347537978125192451380619671735654529337037773027018783155937271632619926292954357316093350167331659540809661000081069921826969907589250 (-211780183112557461123/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p46_0 : ChartTree 30 7 :=
  .split 1 false
    (.split 0 true
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p46_0_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p46_0_1))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p46_0_2))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p46_0_3))
    (.split 1 true
      (.leaf leaf_Hlawka330_advB1Span2Cap64p46_0_4)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p46_0_5))

private theorem support_Hlawka330_advB1Span2Cap64p46_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p46_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p46_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p46_0_0.Valid model_Hlawka330_advB1Span2Cap64p46_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p46_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p46_0_1.Valid model_Hlawka330_advB1Span2Cap64p46_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p46_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p46_0_2.Valid model_Hlawka330_advB1Span2Cap64p46_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p46_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p46_0_3.Valid model_Hlawka330_advB1Span2Cap64p46_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p46_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p46_0_4.Valid model_Hlawka330_advB1Span2Cap64p46_0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p46_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p46_0_5.Valid model_Hlawka330_advB1Span2Cap64p46_0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p46_0_5 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p46_0 : tree_Hlawka330_advB1Span2Cap64p46_0.Valid model_Hlawka330_advB1Span2Cap64p46_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p46_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p46_0_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p46_0_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p46_0_3_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p46_0_4_valid,leaf_Hlawka330_advB1Span2Cap64p46_0_5_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p46_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p46_0.orders model_Hlawka330_advB1Span2Cap64p46_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p46_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p46_0.orders model_Hlawka330_advB1Span2Cap64p46_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p46_0.orders model_Hlawka330_advB1Span2Cap64p46_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p46_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p46_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p46_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p46_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p46_0.signs i (model_Hlawka330_advB1Span2Cap64p46_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p46_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p46_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p46_0 valid_Hlawka330_advB1Span2Cap64p46_0
private def model_Hlawka330_advB1Span2Cap64p46_1 : ChartReplay 128 26 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 3495998069025095810876405154354367223683279174445216021697141624257462206569937087784619510438151861080238754164151035816536131458680254612210782177301653204345017953735430813156631494445963523747053897444626337521364886774194475803612370581684080123175152198906616007824859491964616557928226777961373857718411303672391328879779125446488087144554574594280528340332111732959834689649885827985938216999170871540525859774575886682858582913057264961929578642022072322753421801922707917096614230092462962169018931678785506970887352850827421601499717221163301735670299022109736277034695026891537051059570072264449607811282345836469305606053699702248447801044104183290792658429061 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p46_0_0,cap_Hlawka330_advB1Span2Cap64p46_0_5,cap_Hlawka330_advB1Span2Cap64p46_0_2,cap_Hlawka330_advB1Span2Cap64p46_0_1,cap_Hlawka330_advB1Span2Cap64p46_0_4,cap_Hlawka330_advB1Span2Cap64p46_0_3,cap_Hlawka330_advB1Span2Cap64p46_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p46_1_0 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 369792609288858488986244945282863527545732586909622533945021499004262077006791301424181629000431732012891754542734597784503444780254798528641066722937201373400686402432644950945353327400540120572029620785046938446637672777352867995882543836242176 (-2106823797753920195691/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_1_1 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 1765505706083280801201198583193406582169084110588480705560047841431708379698049075235871287487068530791086488873324733380828643065317256899491217369333875105859114100254053979069784309189078195833239477451241219924014897869750174639748777572003970 (-1053379711591023942489/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_1_2 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 2029758727354338431481527485645034568630015328202800767847343127899060216212671763503248122579999488556386190357375772506793432465274821647584215285942819072814659614263164931476893902125399509641778102963562050899641964969488589488078600272773250 (-1051217411780146597623/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_1_3 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 2217369616780806971369080278172498992765215314796080269376869896709016211585609107020256942309244478824498995572052506545143609919721018171739952474396771255009904175714593449133997881858346358568756410698133921393079922926666236870065547872047234 (-2076160955449727097471/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_1_4 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 2133717604528995257155416402596680298271959868673813963289578094363469060202981073903514928469174652883713516748654342211785683334661283178472736615236659581340924008851589776982966947602850158438771910189636728566891529585028875151318666603688066 (-526654978513981622727/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_1_5 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 2372240607435698442723817624307285792363882007390839804717931125847226612680109917705586240023171359106019454745141414546561884337473548919602640019722537214658060419578509542897246986061783191421913917858758150268299539040645614569752400011731074 (-537033559681861124103/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p46_1 : ChartTree 26 7 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p46_1_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p46_1_1))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p46_1_2))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p46_1_3))
    (.split 1 true
      (.leaf leaf_Hlawka330_advB1Span2Cap64p46_1_4)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p46_1_5))

private theorem support_Hlawka330_advB1Span2Cap64p46_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p46_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p46_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p46_1_0.Valid model_Hlawka330_advB1Span2Cap64p46_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p46_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_1_1_valid : leaf_Hlawka330_advB1Span2Cap64p46_1_1.Valid model_Hlawka330_advB1Span2Cap64p46_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p46_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_1_2_valid : leaf_Hlawka330_advB1Span2Cap64p46_1_2.Valid model_Hlawka330_advB1Span2Cap64p46_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p46_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_1_3_valid : leaf_Hlawka330_advB1Span2Cap64p46_1_3.Valid model_Hlawka330_advB1Span2Cap64p46_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p46_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_1_4_valid : leaf_Hlawka330_advB1Span2Cap64p46_1_4.Valid model_Hlawka330_advB1Span2Cap64p46_1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p46_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_1_5_valid : leaf_Hlawka330_advB1Span2Cap64p46_1_5.Valid model_Hlawka330_advB1Span2Cap64p46_1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p46_1_5 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p46_1 : tree_Hlawka330_advB1Span2Cap64p46_1.Valid model_Hlawka330_advB1Span2Cap64p46_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p46_1_0_valid,leaf_Hlawka330_advB1Span2Cap64p46_1_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p46_1_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p46_1_3_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p46_1_4_valid,leaf_Hlawka330_advB1Span2Cap64p46_1_5_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p46_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p46_1.orders model_Hlawka330_advB1Span2Cap64p46_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p46_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p46_1.orders model_Hlawka330_advB1Span2Cap64p46_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p46_1.orders model_Hlawka330_advB1Span2Cap64p46_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p46_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p46_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p46_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p46_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p46_1.signs i (model_Hlawka330_advB1Span2Cap64p46_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p46_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p46_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p46_1 valid_Hlawka330_advB1Span2Cap64p46_1
private def cap_Hlawka330_advB1Span2Cap64p46_2_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p46_2_3_valid : cap_Hlawka330_advB1Span2Cap64p46_2_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p46_2_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p46_2 : ChartReplay 128 10 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 4456000494366491183686871305447932650038829296164307276900352788908725552969887728002783941654420079462246729533821668616171566085591302856596613244840297420867414232660719381304994787659499865207467825068456383476399886723588016946845407168362701226695469197 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p46_0_0,cap_Hlawka330_advB1Span2Cap64p46_0_5,cap_Hlawka330_advB1Span2Cap64p46_0_1,cap_Hlawka330_advB1Span2Cap64p46_2_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p46_2_0 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 2213723176622483838222108585829134982991586355618661707012428043009175598421852247419591959021657782096352996265556964315492519843010236770442374016079391200163298042443768604668831862385841922628441099408212036478153011162449899043065851816398982 (-214851047499168427641/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_2_1 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 2980485579634780369791324886370960086978771004533666005964503137674428701250003039330196894789384342295629499553583130402763970569656304662845569085875813869830689253113416577828577301415170818593588661167446355329021327906133155992591205796884610 (-2008069837124315144721/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_2_2 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 3460579962015129321083109011340017106133847398087535448777572412010141558993743092153244574323580280035283863939327430399252346760959069326285617593243266249848678905009194195757952326891516115959985738228006585286907270715422736488137860070953090 (-524644122156123660213/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p46_2 : ChartTree 10 4 :=
  .split 1 false
    (.split 1 true
      (.leaf leaf_Hlawka330_advB1Span2Cap64p46_2_0)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p46_2_1))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p46_2_2)

private theorem support_Hlawka330_advB1Span2Cap64p46_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p46_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p46_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p46_2_0.Valid model_Hlawka330_advB1Span2Cap64p46_2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p46_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_2_1_valid : leaf_Hlawka330_advB1Span2Cap64p46_2_1.Valid model_Hlawka330_advB1Span2Cap64p46_2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p46_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_2_2_valid : leaf_Hlawka330_advB1Span2Cap64p46_2_2.Valid model_Hlawka330_advB1Span2Cap64p46_2 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p46_2_2 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p46_2 : tree_Hlawka330_advB1Span2Cap64p46_2.Valid model_Hlawka330_advB1Span2Cap64p46_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB1Span2Cap64p46_2_0_valid,leaf_Hlawka330_advB1Span2Cap64p46_2_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p46_2_2_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p46_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p46_2.orders model_Hlawka330_advB1Span2Cap64p46_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p46_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p46_2.orders model_Hlawka330_advB1Span2Cap64p46_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p46_2.orders model_Hlawka330_advB1Span2Cap64p46_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p46_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_2_3_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p46_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p46_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p46_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p46_2.signs i (model_Hlawka330_advB1Span2Cap64p46_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p46_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p46_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p46_2 valid_Hlawka330_advB1Span2Cap64p46_2
private def cap_Hlawka330_advB1Span2Cap64p46_3_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p46_3_3_valid : cap_Hlawka330_advB1Span2Cap64p46_3_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p46_3_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p46_3 : ChartReplay 128 47 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 4910644043141647299233335293589263810393815186963907423074051537298036463473707001367041793727684072131721595410165710009008730141467989962937437453091460787790298782788114988930979713009025431932110737330884514613952718493616607636736904896912769915367734446447066055614988040922753806404062810781198642866052752738393152351331400325669860237134042413653594555896989034064622156605002639144004047760681336129780131314491854377881124748772662421977652055650434028560141024551372568428308255603293058757872641559109879031262051662823867308053609903833264514598406418961251914492723207342393082905535019854171851273636399942048101872938266386275826158957620699170935299614564715114362480625373994966105186913110794718073153739910537614617264415404074435399578642295982406067584524674255325961346754100350281932339927876635986316170417164924725403720589376287840937842907187368473514747808728409018206907369832454918607244582488520347154665518872817716952460110710712360643580085178568472117689887714244570162013748700013045691774893052327811134589710497795289785647031970452100364570835190534733544370003544508340796518610927407182491390742696946840403798822421038397875753499549821013812348102797419327192555324550388 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p46_0_0,cap_Hlawka330_advB1Span2Cap64p46_0_5,cap_Hlawka330_advB1Span2Cap64p46_0_2,cap_Hlawka330_advB1Span2Cap64p46_3_3,cap_Hlawka330_advB1Span2Cap64p46_0_1,cap_Hlawka330_advB1Span2Cap64p46_2_3,cap_Hlawka330_advB1Span2Cap64p46_0_3,cap_Hlawka330_advB1Span2Cap64p46_0_6,cap_Hlawka330_advB1Span2Cap64p46_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p46_3_0 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 362813516354525678925814974051628733073100536037163436388381101355160415079865618716175600606421942486274558524307687029171418352815172624177546950594915742110996874013918357286114432613892195937506583208897670100644797033763738026641138235789568 (-2117827995382828261737/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_3_1 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 922637738012789452320346075781046475019919013688850723723255193908184269942302605695757792746836503420445516686506834446158185057367660479806310652536170074459910329145453939950169549683165645869802756591908619177272636731861631822319024041623810 (-26900258845030581789/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_3_2 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3559478858112485328003511421310374418049963752565185543139377470451001815010556046453338876003343680239331845856624158104304251184416312333045141318735259160705372455660245313068531640997740740291670441384180437736161243913178743231933744939536514 (-512461373047220451/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_3_3 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3687141979610470513055698960330197772809834441716120562551227260704815271781597807680275824818196834421522710619743406116968205499471147866813542488544774649495427406067838855443188522740744964534932077106695163314220075764640004943727795879604354 (-533557320210231903/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_3_4 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 2481835806138266036423718682840956183675256104920022681833491035207245965536346078748528531142605158102156299107520761379587712714722802825979560506264412623126790508736554222753681059448412216766617545640121113570742121102926451840566324489203842 (-1040693409790541344719/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_3_5 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 2509452273507705023781063011538658935171377465699929341675370431193868805001441175449996292244365447209475925929968114811490234738273406151537238989284270370780112583069106224281686905909672308176266263669523469496116323691891635815865376487440514 (-2140412141251296048639/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_3_6 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 1920439938687558917150416089770680315901326483558807833248897483568385246470215079939743416488171636317980307527637997191902959507515945481100686866061095565700668783140186034886909310136708783193664924473751258445414821462412362470079174414753921 (-1051273819631974412841/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_3_7 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 1648184414501378112763485932263227676578144960050610971306050636492880620959280764285894828375014331337018174748050179589501218887776908631905062644683313823700853996485959139891975375975029453219259368381076211322551307824883816276455102586814727 (-531145401769308774483/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_3_8 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 1330680082983782576161504819044351638907460785595105933618562940551132230739053915981776538125180058123354991897314843187784566238557481149260172093032469754859343297206027840673762984352852441713957924651608822493883270533054127928409962132672775 (-2148463530585570421743/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_3_9 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3499124185022008983817982932501142726599191605765468838012566936694854950752686512853090712018771405738005689427186335588429271571994752847141291671437575891560323667488251624995531775446002111685149635599341915554936158863054994499047747207872641 (-1007544095162204169/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_3_10 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3264869727182673034012712136168721553590963590379059424033603062191244122329022456543005785604764670637554368665872379920676801119477963727843177868763121937947932503165738152764047523213171708751381106216180093922831457211905500174685822209474689 (-94009243903329477/25000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p46_3 : ChartTree 47 9 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p46_3_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p46_3_1))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p46_3_2))
      (.split 2 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p46_3_3)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p46_3_4)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p46_3_5))))
    (.split 0 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p46_3_6)
      (.split 2 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p46_3_7)
        (.split 1 true
          (.split 1 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p46_3_8)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p46_3_9))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p46_3_10))))

private theorem support_Hlawka330_advB1Span2Cap64p46_3 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p46_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p46_3_0_valid : leaf_Hlawka330_advB1Span2Cap64p46_3_0.Valid model_Hlawka330_advB1Span2Cap64p46_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p46_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_3_1_valid : leaf_Hlawka330_advB1Span2Cap64p46_3_1.Valid model_Hlawka330_advB1Span2Cap64p46_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p46_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_3_2_valid : leaf_Hlawka330_advB1Span2Cap64p46_3_2.Valid model_Hlawka330_advB1Span2Cap64p46_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p46_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_3_3_valid : leaf_Hlawka330_advB1Span2Cap64p46_3_3.Valid model_Hlawka330_advB1Span2Cap64p46_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p46_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_3_4_valid : leaf_Hlawka330_advB1Span2Cap64p46_3_4.Valid model_Hlawka330_advB1Span2Cap64p46_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p46_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_3_5_valid : leaf_Hlawka330_advB1Span2Cap64p46_3_5.Valid model_Hlawka330_advB1Span2Cap64p46_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p46_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_3_6_valid : leaf_Hlawka330_advB1Span2Cap64p46_3_6.Valid model_Hlawka330_advB1Span2Cap64p46_3 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p46_3_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_3_7_valid : leaf_Hlawka330_advB1Span2Cap64p46_3_7.Valid model_Hlawka330_advB1Span2Cap64p46_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p46_3_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_3_8_valid : leaf_Hlawka330_advB1Span2Cap64p46_3_8.Valid model_Hlawka330_advB1Span2Cap64p46_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p46_3_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_3_9_valid : leaf_Hlawka330_advB1Span2Cap64p46_3_9.Valid model_Hlawka330_advB1Span2Cap64p46_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p46_3_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_3_10_valid : leaf_Hlawka330_advB1Span2Cap64p46_3_10.Valid model_Hlawka330_advB1Span2Cap64p46_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p46_3_10 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p46_3 : tree_Hlawka330_advB1Span2Cap64p46_3.Valid model_Hlawka330_advB1Span2Cap64p46_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p46_3_0_valid,leaf_Hlawka330_advB1Span2Cap64p46_3_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p46_3_2_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p46_3_3_valid,⟨leaf_Hlawka330_advB1Span2Cap64p46_3_4_valid,leaf_Hlawka330_advB1Span2Cap64p46_3_5_valid⟩⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p46_3_6_valid,⟨leaf_Hlawka330_advB1Span2Cap64p46_3_7_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p46_3_8_valid,leaf_Hlawka330_advB1Span2Cap64p46_3_9_valid⟩,leaf_Hlawka330_advB1Span2Cap64p46_3_10_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p46_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p46_3.orders model_Hlawka330_advB1Span2Cap64p46_3.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p46_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p46_3.orders model_Hlawka330_advB1Span2Cap64p46_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p46_3.orders model_Hlawka330_advB1Span2Cap64p46_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p46_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_3_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_2_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_4_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p46_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p46_3.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p46_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p46_3.signs i (model_Hlawka330_advB1Span2Cap64p46_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p46_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p46_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p46_3 valid_Hlawka330_advB1Span2Cap64p46_3
private def model_Hlawka330_advB1Span2Cap64p46_4 : ChartReplay 128 13 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1710857381640145144174040411729211911547589754582703382611585965304911652528991469843872754351719725263679744404310920089214844757097323739828470607726172107589997853488577283676615818250994764625218110727313498421997871348457627981389304836932694159777730801618789589106407135935221513840730979106868704395957166991332495995026531648500 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p46_0_0,cap_Hlawka330_advB1Span2Cap64p46_0_5,cap_Hlawka330_advB1Span2Cap64p46_0_2,cap_Hlawka330_advB1Span2Cap64p46_3_3,cap_Hlawka330_advB1Span2Cap64p46_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p46_4_0 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 493374905953921074627551581443789627026320241633745713530923359191258730738266933232043556879636891744067475077112684495466654343494709661407873368755990580108851351879764045355791009819628921829914971428406967927548465225755497273519490888638720 (-1048006911520351328067/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_4_1 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 949195449715557956680091753851271944982125404257168835567320897234663152537756216566415901985947889169293013836581447818585538160136940843453905383265520878964838732130789816367763464632956185852639652131862826476542862278250525871343216771506306 (-1038091379581384341/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_4_2 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 2618950082733848829558825211003891751455090579358213052012318884346832437501325831934468345553064090731146984647498473247929604410262942478030002823864550905730674113865355486964648836149758107734512664678253009062353145115991307238264167799922818 (-2113711437454019630319/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_4_3 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 2925380066484205693051047106067525435880007090278019371206510127912138191884583323822126624210552436798643341654246313986743902512624343880229177400617392480740732619956909454693068969891484100116738890635495240932244084384811572228676724980613250 (-263163954562755811011/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p46_4_4 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 1959392525484590276607897117504100360666443613832320075022627875826473505984735066825215239817305849903240235202545300309356183138353902176066694657209466461426056545847731374966422543649681094634334049129032772284408770821179242115034066632298626 (-2109971273786366476287/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p46_4 : ChartTree 13 5 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p46_4_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p46_4_1))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p46_4_2))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p46_4_3))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p46_4_4)

private theorem support_Hlawka330_advB1Span2Cap64p46_4 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p46_4.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p46_4_0_valid : leaf_Hlawka330_advB1Span2Cap64p46_4_0.Valid model_Hlawka330_advB1Span2Cap64p46_4 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p46_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_4_1_valid : leaf_Hlawka330_advB1Span2Cap64p46_4_1.Valid model_Hlawka330_advB1Span2Cap64p46_4 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p46_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_4_2_valid : leaf_Hlawka330_advB1Span2Cap64p46_4_2.Valid model_Hlawka330_advB1Span2Cap64p46_4 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p46_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_4_3_valid : leaf_Hlawka330_advB1Span2Cap64p46_4_3.Valid model_Hlawka330_advB1Span2Cap64p46_4 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p46_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p46_4_4_valid : leaf_Hlawka330_advB1Span2Cap64p46_4_4.Valid model_Hlawka330_advB1Span2Cap64p46_4 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p46_4) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p46_4_4 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p46_4 : tree_Hlawka330_advB1Span2Cap64p46_4.Valid model_Hlawka330_advB1Span2Cap64p46_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p46_4_0_valid,leaf_Hlawka330_advB1Span2Cap64p46_4_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p46_4_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p46_4_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p46_4_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p46_4 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p46_4.orders model_Hlawka330_advB1Span2Cap64p46_4.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p46_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p46_4.orders model_Hlawka330_advB1Span2Cap64p46_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p46_4.orders model_Hlawka330_advB1Span2Cap64p46_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p46_4.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_3_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p46_0_4_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p46_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p46_4.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p46_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p46_4.signs i (model_Hlawka330_advB1Span2Cap64p46_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p46_4 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p46_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p46_4 valid_Hlawka330_advB1Span2Cap64p46_4
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![false,false,true]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p46_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p46_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p46_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p46_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p46_4 p ha hb X h

#print axioms solution
