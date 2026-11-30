-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p70
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:56:26.445976+00:00
-- url     : https://prove2.me/submissions/c98f31b4-2ee9-4156-9dd6-6f29fc5a86d1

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
private def cap_Hlawka330_advB1Span2Cap64p70_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p70_0_0_valid : cap_Hlawka330_advB1Span2Cap64p70_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p70_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p70_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(354013/6250000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p70_0_1_valid : cap_Hlawka330_advB1Span2Cap64p70_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p70_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p70_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(1125603/20000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p70_0_2_valid : cap_Hlawka330_advB1Span2Cap64p70_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p70_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p70_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p70_0_3_valid : cap_Hlawka330_advB1Span2Cap64p70_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p70_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p70_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p70_0_4_valid : cap_Hlawka330_advB1Span2Cap64p70_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p70_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p70_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p70_0_5_valid : cap_Hlawka330_advB1Span2Cap64p70_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p70_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p70_0 : ChartReplay 128 33 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 35674926314203555832881378332612742181093759697692854245606621110028987148567927041222445246520877636671935119413962414087394230567522364394801156619902215531551124267268404099844670773648040733982638227101529788809561513690520786605531462095657461387220874558599393973099933191238940914948154985335392242961283490085262327509598722833429163833479731062698482434939365246748058498377061399775799070086823250733863016500388616999280360251400665112446863303873473067512609150020654688519261248309059862278369339587764066709595066672412967559427816146042443145236539791970791284810475049282804568262979439843395919363176353440486694919780926988021312703176762833861618904109554757133503038786192382627728587816786189440089913761969525823912506299062738368795466413327019592449892448838850185350711736126383441523054542341951070681310983908210259300227892769 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p70_0_0,cap_Hlawka330_advB1Span2Cap64p70_0_1,cap_Hlawka330_advB1Span2Cap64p70_0_2,cap_Hlawka330_advB1Span2Cap64p70_0_3,cap_Hlawka330_advB1Span2Cap64p70_0_4,cap_Hlawka330_advB1Span2Cap64p70_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p70_0_0 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3736213851341887212963429272135718387391469791447883024631221713512319007539185522917894644130582632315229454593107791417744514523409357410611877889420425053004001107180027973274731763234327537167257859489044847017862946210568292850443369765277824 (-10758121212295791/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_0_1 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3671313155224069372115742816255970949518713634162617122052992208875120126858505254138996782033157464470382111966049411310461958058666707146246634438525203527242025539316198119388793336141009269859499966449666685849509062723403237286886428848971906 (-26428112729850063/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_0_2 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3382849172626645895088536974734816146836612252245189650028798911410351466514489522512839131107311485063320692177420197371586877469749835994683314355005882600760105028964795372399473765900900220997459461265330490850537936946596785891603419626512512 (-974063673299612613/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_0_3 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3115486225889796781432136246881283660324255979465916804078850022775608525977902537757779649380096345556218174941637698288385064221061757303999044166069045613801702182502937839505103325712475986393344347087979567977313870177557535242578213198954626 (-22426967229862763703/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_0_4 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3319507176976377091556975877906395706832953445808452878342249650941666360784025695447762847710168720689640862510898489218923120616862197933531874509708126014820766113067125696910250189265353820136130532705482724532534513583390013953286012021989506 (-477912428996080383/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_0_5 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3109233165120707145997988623917139782910909245785822960637232246919149094278107294463861038283997037379267574153211053191303605693813409057921081210051275510896789700435310125744275997611663621754368670459227577118770438288573013891569835419648261 (-11190977284899938643/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_0_6 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3615524899908203722861963510509786412572328595789791499301643236011220291162022573344337446309497531254433668903757585173683036885839827166893223836980741576944573979259226265487903486634623707090103013830832732232734635124378744305722603951267972 (-65066295817267647/15625000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_0_7 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3617205447920740157407643043535454294933428795733750445900339162319193992396755284854385685356384592709943064122478934416467775112143542189928682789028740999091809315683303102613155384071524300549154737317978785020960986893060319633428694997000326 (-5207723163990944019/1250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p70_0 : ChartTree 33 6 :=
  .split 1 true
    (.split 1 false
      (.split 2 true
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.leaf leaf_Hlawka330_advB1Span2Cap64p70_0_0)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p70_0_1))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p70_0_2))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p70_0_3))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p70_0_4))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p70_0_5))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p70_0_6))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p70_0_7)

private theorem support_Hlawka330_advB1Span2Cap64p70_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p70_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p70_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p70_0_0.Valid model_Hlawka330_advB1Span2Cap64p70_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p70_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p70_0_1.Valid model_Hlawka330_advB1Span2Cap64p70_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p70_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p70_0_2.Valid model_Hlawka330_advB1Span2Cap64p70_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p70_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p70_0_3.Valid model_Hlawka330_advB1Span2Cap64p70_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p70_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p70_0_4.Valid model_Hlawka330_advB1Span2Cap64p70_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p70_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p70_0_5.Valid model_Hlawka330_advB1Span2Cap64p70_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p70_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_0_6_valid : leaf_Hlawka330_advB1Span2Cap64p70_0_6.Valid model_Hlawka330_advB1Span2Cap64p70_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p70_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_0_7_valid : leaf_Hlawka330_advB1Span2Cap64p70_0_7.Valid model_Hlawka330_advB1Span2Cap64p70_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p70_0_7 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p70_0 : tree_Hlawka330_advB1Span2Cap64p70_0.Valid model_Hlawka330_advB1Span2Cap64p70_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p70_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p70_0_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_0_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_0_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_0_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_0_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_0_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_0_7_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p70_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p70_0.orders model_Hlawka330_advB1Span2Cap64p70_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p70_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p70_0.orders model_Hlawka330_advB1Span2Cap64p70_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p70_0.orders model_Hlawka330_advB1Span2Cap64p70_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p70_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p70_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p70_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p70_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p70_0.signs i (model_Hlawka330_advB1Span2Cap64p70_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p70_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p70_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p70_0 valid_Hlawka330_advB1Span2Cap64p70_0
private def cap_Hlawka330_advB1Span2Cap64p70_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p70_1_1_valid : cap_Hlawka330_advB1Span2Cap64p70_1_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p70_1_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p70_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p70_1_2_valid : cap_Hlawka330_advB1Span2Cap64p70_1_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p70_1_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p70_1_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(5091907/50000000:ℚ),(568489/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p70_1_3_valid : cap_Hlawka330_advB1Span2Cap64p70_1_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p70_1_3) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p70_1_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(5091907/50000000:ℚ),(1125603/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p70_1_5_valid : cap_Hlawka330_advB1Span2Cap64p70_1_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p70_1_5) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p70_1_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p70_1_7_valid : cap_Hlawka330_advB1Span2Cap64p70_1_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p70_1_7) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p70_1_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p70_1_8_valid : cap_Hlawka330_advB1Span2Cap64p70_1_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p70_1_8) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p70_1_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p70_1_9_valid : cap_Hlawka330_advB1Span2Cap64p70_1_9.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p70_1_9) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p70_1 : ChartReplay 128 40 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 598320444119942721498629966439051478369808773216453731261457498909641745529256751908987852885270011180335284324053574174153621260466878808711080845612140312461708426822327075758786990863425507502083336564359152828006213677012815166772072906740643573124085904141019464219965804223627822589585212289186514015565731630457308554766859729616684227401376883995676613189946315070960209171621072616331457946757672279093619207641113867912962127909483371215117602119953833260833952392171243677762407886352148473992628293999824520853376567834464505086753455983063043876907149902732456646074071744602038546415919615575539252867158859844856545771640896881232898865476074374125413932805809020198823725234729496133676871921848340538302297889595120175854827476205184830180801595039706887656905610053428237212079294139965877805057203612451574596407749969879835255105995294587702741606999839486101208116624590753945969888425264637847096783912300735972923687842290680846042058257441588222082610106148255159127223605969796855360604938875925383389436868038 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p70_0_0,cap_Hlawka330_advB1Span2Cap64p70_1_1,cap_Hlawka330_advB1Span2Cap64p70_1_2,cap_Hlawka330_advB1Span2Cap64p70_1_3,cap_Hlawka330_advB1Span2Cap64p70_0_1,cap_Hlawka330_advB1Span2Cap64p70_1_5,cap_Hlawka330_advB1Span2Cap64p70_0_2,cap_Hlawka330_advB1Span2Cap64p70_1_7,cap_Hlawka330_advB1Span2Cap64p70_1_8,cap_Hlawka330_advB1Span2Cap64p70_1_9,cap_Hlawka330_advB1Span2Cap64p70_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p70_1_0 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3733883250062938283723697075617208630360467017722560895026554972740239006126449835634039566468862840635662038444786337331316761675736210854303840930546734188534567464169760628243897070215001895129091836048736590571965396324318549501078022668480640 (-537570519181947519/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_1_1 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3694268446082542279997811205418457642786771399108486850343520627945699104753878233879822307034376066752422013107740943544486319243632228548533673213854879136247747727650310550927030225688360329313429925381405437377191731092537426555134008243867776 (-531867142769303031/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_1_2 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3633909006403623986947262954468082957838748326692288608103727105687696405044930336691431022298283842680194689519957505881155197161330696799697101024045463174683652609065939117180580399838100191044539962460658372736361287244468995056993527353356418 (-523177134298011411/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_1_3 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3691150888865857373114591936814818480473975564400477605760566946750212000492910483524517299283639430997490506733516229004479889279265546543439511274867786042575438966372937251470796915672938617607468562981624545101679064222136957200563845334945920 (-1062836637044356281/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_1_4 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3044170951981411611163778673556506109340448039871222174137832968995138545773654845084751298318658609966629158445959392408022245477677401117942292800801357960617783772177272606805312401405332775735726701087222383497004729481782160026097735656145026 (-109568006749019379/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_1_5 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3377525935213903319606945173108404726487095020557260955996748509539937364273380988088313921844757820081149666462078349635486333080274246180198441316841553555354165045543798567089235896629751450421802409827519205469239131649863450576764669787910272 (-972530868640187631/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_1_6 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3465685577316204563630931726355689789789019868384544316786823464950808279677952257195405878691537555202428442836154725929521742113148104562843172077676638578053052646530828022667550233342999458388582204101084755512725527109946700687989347897483392 (-99791572938748551/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_1_7 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3575310782083721187086887988674672374450174002963764584883727180161358167997640516456337260730095797887110238778868889436355192916896660515120504490527679877319961788428896886341814469092003379558094442890736610262549257911029977502730357590519942 (-128685177341702517/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_1_8 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3606380759990763928209073951685668867000351538701770739683696254537257862846967416691728512300262211499141310414443962939590655501952360908225490752622936167692715842171890052167782755482681269094794018776289889242652626891893296945857307239489664 (-519213876934230003/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_1_9 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3723716351337993692557249323097286736675903787265715441830846384159179016119287122568841821295229031125902963475983460136459517610871707686186059758962136521165962913332967789718493629607653639886127856958437025567058766768717078409598525749575812 (-1072213594165919073/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p70_1 : ChartTree 40 11 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.split 1 true
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p70_1_0)
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p70_1_1))
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p70_1_2))
                (.leaf leaf_Hlawka330_advB1Span2Cap64p70_1_3))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p70_1_4))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p70_1_5))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p70_1_6))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p70_1_7))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p70_1_8))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p70_1_9)

private theorem support_Hlawka330_advB1Span2Cap64p70_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p70_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p70_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p70_1_0.Valid model_Hlawka330_advB1Span2Cap64p70_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p70_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_1_1_valid : leaf_Hlawka330_advB1Span2Cap64p70_1_1.Valid model_Hlawka330_advB1Span2Cap64p70_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p70_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_1_2_valid : leaf_Hlawka330_advB1Span2Cap64p70_1_2.Valid model_Hlawka330_advB1Span2Cap64p70_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p70_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_1_3_valid : leaf_Hlawka330_advB1Span2Cap64p70_1_3.Valid model_Hlawka330_advB1Span2Cap64p70_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p70_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_1_4_valid : leaf_Hlawka330_advB1Span2Cap64p70_1_4.Valid model_Hlawka330_advB1Span2Cap64p70_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p70_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_1_5_valid : leaf_Hlawka330_advB1Span2Cap64p70_1_5.Valid model_Hlawka330_advB1Span2Cap64p70_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p70_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_1_6_valid : leaf_Hlawka330_advB1Span2Cap64p70_1_6.Valid model_Hlawka330_advB1Span2Cap64p70_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p70_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_1_7_valid : leaf_Hlawka330_advB1Span2Cap64p70_1_7.Valid model_Hlawka330_advB1Span2Cap64p70_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p70_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_1_8_valid : leaf_Hlawka330_advB1Span2Cap64p70_1_8.Valid model_Hlawka330_advB1Span2Cap64p70_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p70_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_1_9_valid : leaf_Hlawka330_advB1Span2Cap64p70_1_9.Valid model_Hlawka330_advB1Span2Cap64p70_1 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p70_1_9 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p70_1 : tree_Hlawka330_advB1Span2Cap64p70_1.Valid model_Hlawka330_advB1Span2Cap64p70_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p70_1_0_valid,leaf_Hlawka330_advB1Span2Cap64p70_1_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_1_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_1_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_1_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_1_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_1_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_1_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_1_8_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_1_9_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p70_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p70_1.orders model_Hlawka330_advB1Span2Cap64p70_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p70_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p70_1.orders model_Hlawka330_advB1Span2Cap64p70_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p70_1.orders model_Hlawka330_advB1Span2Cap64p70_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p70_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_9_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p70_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p70_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p70_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p70_1.signs i (model_Hlawka330_advB1Span2Cap64p70_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p70_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p70_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p70_1 valid_Hlawka330_advB1Span2Cap64p70_1
private def cap_Hlawka330_advB1Span2Cap64p70_2_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p70_2_6_valid : cap_Hlawka330_advB1Span2Cap64p70_2_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p70_2_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p70_2_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p70_2_8_valid : cap_Hlawka330_advB1Span2Cap64p70_2_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p70_2_8) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p70_2 : ChartReplay 128 83 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2993659810209943822486785426815651121216245237227904475224347963831845088819920741073479604487235549401282903063491732372416502929844252428818376847752037081432660526585287670115679740999537523936720676393201507958351057275558581982661445367431088881402883797503831699921276998545100072384106689670218958850922104669507796410631487733030210410715105707891262859156942413529673313481720419952094944098412491455046605820207443947660258143106033257558363094313009099313623426051823823841462978013684778975730678508231360083529264978427877272491760761421298292248834090640685512700677248837379381095688436173411893958913914863487459872872443635112315132873609564686437777108393624669736957737792869067423965692651171094856363286967966069830474069190129377819458248222007710688308062769034121453465060152333361854919556222055884018903752748506408483482181138146569800551926622315757027429620095635514207293183300771855612716189218672220923787996549573671714237396044657770095041801645045810955519195119491595313571241002119764558274891434859131584921514947152806108400998995152046049523617203735290860260928738076065450245312553816890442284818725910788801887052086416817463497626368110234830936033242721500241558453462592177077901988788736023584693410760667316543267733844481708272323983226445812253094839111410424900345030826625623824694139187294948305057517690163898781969896574599599131608300301467353696851913002852313698549910526074038613576619324215576406016087555674988077106432382128564192461803342772542175999524631924066662444221006389846735312912197204360620226748878963193297947143113921331842910090637040223616919557304294696830057911914347146420253142521926975930459210689345999298326168870439281150666480179163198514711993153830586042253803840590587371367762748878326736587839658448600819540453928067491879495407790788241468324617301498450796652447558152839412301747450302268812713898745347772096942898064447015602163651199280045515551781467274213803035179664786578657493706453946399814575151929261407483404528280451564107803369652745825753109260585802676848571502246493734009246416126971178586205285261260949515473968415768257140574098377 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p70_0_0,cap_Hlawka330_advB1Span2Cap64p70_1_2,cap_Hlawka330_advB1Span2Cap64p70_1_5,cap_Hlawka330_advB1Span2Cap64p70_1_7,cap_Hlawka330_advB1Span2Cap64p70_1_9,cap_Hlawka330_advB1Span2Cap64p70_0_3,cap_Hlawka330_advB1Span2Cap64p70_2_6,cap_Hlawka330_advB1Span2Cap64p70_0_4,cap_Hlawka330_advB1Span2Cap64p70_2_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p70_2_0 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3736073119771649795537873341095923449266604381457514053149753598133859865694123302687773758212632989841924104088961417735034967343832503872422283842380479852857154414865340733063721845359052566831023665957855624738177911415605236967946226015666432 (-268942897866974871/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_2_1 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3662685864565972348394682949260933734422422047739358356929759214695034378953841808758543059805499847231308960841762968593454004634079614103239432515201309975451044302013066227878986250729112159387877832345200388201683392991126583669793578849665280 (-527320181099033247/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_2_2 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3371101824246451146228165450343068803032262475359136930191622157972427157989891704795796759218915314448905340943237480483646196488124861563008241839511529993859947679455560164705818552394648491121225289929886141020195450100217181878405869454217346 (-48534056674149921/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_2_3 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3601661290447373182008765619940990364898134977855942213422918623027896939913463227077560441011123271992950955856880475995579438353685000357485851932969526248672975793578952129237041170044910190827665648396672394005448220325515647473332688054124804 (-518534413387502307/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_2_4 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3648948139924494104409812581257364145139551539467718095034830353809293278000334510470952256239355603273255888976040143076735044003068474078340690910582794504401398033037140439763023763342523782958445128908645008453620825641812223745735009973567748 (-525342337527469317/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_2_5 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3726863836478832336929121167884394144928311702657166221571288684936382325969137317877470197861872501146244683193180707470389612803326483816829340654830564124900029021248625213781735572150228645334853791209857715153182947184370784886294858063937796 (-536559929641640517/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_2_6 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3702768601668581798019976750153877690899390801260087329062921291576836633909354952887426960262800840007488030952704458785447709095335335946850947493804695006905119936842888562569756303536017593489110352360735060904518600913677299162834957591281924 (-266545463107699011993/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_2_7 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3724488851228815128415877775490760985542075827749033417367457207091169104680711913794443374757558751755794134980931318997599801983482239416160633886938581120239240905952291669762240474804927726197987702151077896934384911657971138043102112839631104 (-536218016109929172801/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_2_8 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3672995266052488255884500681618759763998424549123761290212656132742739695743570406883709526987869370995458648977738563605181530283073743550010377274446335513780684698184311292140755121554866784565511430852864525070698213532919557298310799485653121 (-1057608863351609020263/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_2_9 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3694565641569571214111790096069312847831250888640796190696563768395171490965967267229061676728072000419547661604541110851276929131832799457860016605589898370667016490359534466962149900240302218025629154677955894818714148246661802807849800228286592 (-531909928545687201/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_2_10 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3630063307220255292816404269658520328603798883712466452636350121937170273252792912762467917757428894044863969895115923017594547725357817633861754796235502263499688953536606221359521858061976039208017956358673233530693852300277589808856754499141896 (-1045246944194616729/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_2_11 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3492853620715032140489645260245794395165479482726613673390282943628491607344294564820668781838205847709727734265771465693352478992329441044063397644232541127131807026894371705278006473914429617574023588452165697647096639212021528097371297523818760 (-502869271188560477973/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_2_12 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 2687662512836518997076917223095063634928760429819226176105879180503350914693073890291586697436569597371551543903455717581804116195416203629855485322101215753101003306930147026817999647394487883233790810276880769026148785432716788397315974628901128 (-1054175456212873632123/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_2_13 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 2473229561400722745052122513897394106159521372052451056581169291998468205001982744391109732916328898932783015874139270261398337934987583354401856714548700926014239448300819277305844830385638302417445696300777268348169344387411957218662765981860104 (-268967722071314373/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_2_14 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 2772065301838382158140389877552955080813514768789466171745170297162844085159402579617536104288772022603036604112565956030073350489830019082053586480629840665055443469567568816369310844880664218215074894229031349465926160589670375410942279007338760 (-1071814569654411801231/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p70_2 : ChartTree 83 9 :=
  .split 0 false
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p70_2_0)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p70_2_1))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p70_2_2))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p70_2_3))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p70_2_4))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p70_2_5))
      (.split 2 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p70_2_6)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p70_2_7)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p70_2_8))))
    (.split 0 true
      (.leaf leaf_Hlawka330_advB1Span2Cap64p70_2_9)
      (.split 2 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p70_2_10)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p70_2_11)
          (.split 1 true
            (.split 1 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p70_2_12)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p70_2_13))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p70_2_14)))))

private theorem support_Hlawka330_advB1Span2Cap64p70_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p70_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p70_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p70_2_0.Valid model_Hlawka330_advB1Span2Cap64p70_2 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p70_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_2_1_valid : leaf_Hlawka330_advB1Span2Cap64p70_2_1.Valid model_Hlawka330_advB1Span2Cap64p70_2 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p70_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_2_2_valid : leaf_Hlawka330_advB1Span2Cap64p70_2_2.Valid model_Hlawka330_advB1Span2Cap64p70_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p70_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_2_3_valid : leaf_Hlawka330_advB1Span2Cap64p70_2_3.Valid model_Hlawka330_advB1Span2Cap64p70_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p70_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_2_4_valid : leaf_Hlawka330_advB1Span2Cap64p70_2_4.Valid model_Hlawka330_advB1Span2Cap64p70_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p70_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_2_5_valid : leaf_Hlawka330_advB1Span2Cap64p70_2_5.Valid model_Hlawka330_advB1Span2Cap64p70_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p70_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_2_6_valid : leaf_Hlawka330_advB1Span2Cap64p70_2_6.Valid model_Hlawka330_advB1Span2Cap64p70_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p70_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_2_7_valid : leaf_Hlawka330_advB1Span2Cap64p70_2_7.Valid model_Hlawka330_advB1Span2Cap64p70_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p70_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_2_8_valid : leaf_Hlawka330_advB1Span2Cap64p70_2_8.Valid model_Hlawka330_advB1Span2Cap64p70_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p70_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_2_9_valid : leaf_Hlawka330_advB1Span2Cap64p70_2_9.Valid model_Hlawka330_advB1Span2Cap64p70_2 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p70_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_2_10_valid : leaf_Hlawka330_advB1Span2Cap64p70_2_10.Valid model_Hlawka330_advB1Span2Cap64p70_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p70_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_2_11_valid : leaf_Hlawka330_advB1Span2Cap64p70_2_11.Valid model_Hlawka330_advB1Span2Cap64p70_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p70_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_2_12_valid : leaf_Hlawka330_advB1Span2Cap64p70_2_12.Valid model_Hlawka330_advB1Span2Cap64p70_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p70_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_2_13_valid : leaf_Hlawka330_advB1Span2Cap64p70_2_13.Valid model_Hlawka330_advB1Span2Cap64p70_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p70_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_2_14_valid : leaf_Hlawka330_advB1Span2Cap64p70_2_14.Valid model_Hlawka330_advB1Span2Cap64p70_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p70_2_14 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p70_2 : tree_Hlawka330_advB1Span2Cap64p70_2.Valid model_Hlawka330_advB1Span2Cap64p70_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p70_2_0_valid,leaf_Hlawka330_advB1Span2Cap64p70_2_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_2_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_2_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_2_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_2_5_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p70_2_6_valid,⟨leaf_Hlawka330_advB1Span2Cap64p70_2_7_valid,leaf_Hlawka330_advB1Span2Cap64p70_2_8_valid⟩⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p70_2_9_valid,⟨leaf_Hlawka330_advB1Span2Cap64p70_2_10_valid,⟨leaf_Hlawka330_advB1Span2Cap64p70_2_11_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p70_2_12_valid,leaf_Hlawka330_advB1Span2Cap64p70_2_13_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_2_14_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p70_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p70_2.orders model_Hlawka330_advB1Span2Cap64p70_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p70_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p70_2.orders model_Hlawka330_advB1Span2Cap64p70_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p70_2.orders model_Hlawka330_advB1Span2Cap64p70_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p70_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_9_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_2_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_2_8_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p70_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p70_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p70_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p70_2.signs i (model_Hlawka330_advB1Span2Cap64p70_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p70_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p70_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p70_2 valid_Hlawka330_advB1Span2Cap64p70_2
private def model_Hlawka330_advB1Span2Cap64p70_3 : ChartReplay 128 26 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 6945493568952490470798170892443908517000326025214135757634948067429737599745801317257345013802254636954909329147170081540355516725412201948937090276379771072692787091197279853957978447489687723975276910612053786220488947869918930577087935326910907785392376174926659323025898385572884221905043342822743133779110782521263833737230648873286726366539707663432679069556222665087630760361648094704643862217677043725251824987719076995758033896498561286813555161103296898648967691142800752818793898130704860374333736795124260002456048848148528480794168640575143020829444119322665489153362802541389336899669404871688779630643720438153491742495787240282257017290817790653005336970558 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p70_0_0,cap_Hlawka330_advB1Span2Cap64p70_0_3,cap_Hlawka330_advB1Span2Cap64p70_1_7,cap_Hlawka330_advB1Span2Cap64p70_2_6,cap_Hlawka330_advB1Span2Cap64p70_1_9,cap_Hlawka330_advB1Span2Cap64p70_0_4,cap_Hlawka330_advB1Span2Cap64p70_1_8,cap_Hlawka330_advB1Span2Cap64p70_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p70_3_0 : ReplayLeaf 26 8 := (decodeReplayLeaf 16 3733909010478071795500973980521930607015321853623469970990633914640029061094982163337178724940032011714968721273848958101325942822531996770632213348020767942135962894872996875707606067919144190324159524904680674119595008696535981022549135308882176 (-2150296910334082617231/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_3_1 : ReplayLeaf 26 8 := (decodeReplayLeaf 16 3470501811209665663240229673349580593403923528341367302905443042606572368899014027828079085003523872743679931269045878351860943505730756980963096249439313653788775572633324234141463698668082978506519674901942068273658346562457557794947280417587456 (-99930252506847267/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_3_2 : ReplayLeaf 26 8 := (decodeReplayLeaf 16 3286187343277658600031416308533782798587828113795676453574077259688634084567759763527078866851866703404262322806093685765299896638280695877409239502414331597878422013189744688970398994782133689422844570319756726598605407869434490166455166309904514 (-946230689588854257/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_3_3 : ReplayLeaf 26 8 := (decodeReplayLeaf 16 3258625001431624280756290466293492973784425798742645650976700927788599120005609201142264948814934894327997454933108774000880523922347303729633351204672031768658954063230393549316395153294753918353851227085052266982279609744659533315732756608057604 (-938294342066366691/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_3_4 : ReplayLeaf 26 8 := (decodeReplayLeaf 16 3392269904908393112680311397513812185308321019729413269113393010673649995013591506650551399940021326129539694446209309778428682679872802369877142197871780661229330165172811665836385005234767205907124150689276929667888240092781491924711006966403200 (-976776304747601919/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_3_5 : ReplayLeaf 26 8 := (decodeReplayLeaf 16 3633308416259900079427822537343899074997597363716880734317469803918143514660111875943842754766370534118845177291931552070070398463926412277651446109287686495350429044459878992483542060021676839394474932957265306895675147722996256121743557914128516 (-130772671596232131/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_3_6 : ReplayLeaf 26 8 := (decodeReplayLeaf 16 3565095253737892079979507687804236417492766159460585166565766489316409250229563428851212451004078036071823499724704885907161198562361769066476027157909254587116219557157741877585698973231367804419099779590985507889989530771402603328940408552538246 (-2053079876678742529029/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p70_3 : ChartTree 26 8 :=
  .split 1 true
    (.split 1 false
      (.split 0 false
        (.split 2 true
          (.split 0 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p70_3_0)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p70_3_1))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p70_3_2))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p70_3_3))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p70_3_4))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p70_3_5))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p70_3_6)

private theorem support_Hlawka330_advB1Span2Cap64p70_3 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p70_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p70_3_0_valid : leaf_Hlawka330_advB1Span2Cap64p70_3_0.Valid model_Hlawka330_advB1Span2Cap64p70_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p70_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_3_1_valid : leaf_Hlawka330_advB1Span2Cap64p70_3_1.Valid model_Hlawka330_advB1Span2Cap64p70_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p70_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_3_2_valid : leaf_Hlawka330_advB1Span2Cap64p70_3_2.Valid model_Hlawka330_advB1Span2Cap64p70_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p70_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_3_3_valid : leaf_Hlawka330_advB1Span2Cap64p70_3_3.Valid model_Hlawka330_advB1Span2Cap64p70_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p70_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_3_4_valid : leaf_Hlawka330_advB1Span2Cap64p70_3_4.Valid model_Hlawka330_advB1Span2Cap64p70_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p70_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_3_5_valid : leaf_Hlawka330_advB1Span2Cap64p70_3_5.Valid model_Hlawka330_advB1Span2Cap64p70_3 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p70_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_3_6_valid : leaf_Hlawka330_advB1Span2Cap64p70_3_6.Valid model_Hlawka330_advB1Span2Cap64p70_3 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p70_3_6 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p70_3 : tree_Hlawka330_advB1Span2Cap64p70_3.Valid model_Hlawka330_advB1Span2Cap64p70_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p70_3_0_valid,leaf_Hlawka330_advB1Span2Cap64p70_3_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_3_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_3_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_3_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_3_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_3_6_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p70_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p70_3.orders model_Hlawka330_advB1Span2Cap64p70_3.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p70_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p70_3.orders model_Hlawka330_advB1Span2Cap64p70_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p70_3.orders model_Hlawka330_advB1Span2Cap64p70_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p70_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_2_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_9_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p70_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p70_3.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p70_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p70_3.signs i (model_Hlawka330_advB1Span2Cap64p70_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p70_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p70_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p70_3 valid_Hlawka330_advB1Span2Cap64p70_3
private def cap_Hlawka330_advB1Span2Cap64p70_4_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(568489/50000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p70_4_6_valid : cap_Hlawka330_advB1Span2Cap64p70_4_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p70_4_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p70_4 : ChartReplay 128 58 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 6317495523432412750520808806241445670661318968510346634252368430214465701377370573968583646987870206968111295929543408457475669745649106034655864581660400705024734607794540582135590130806894477865297655445602406815753542141792028745006288224435395088837516886829287169263645491766902883032416069760557411707915646261632608510709241493051444310487032084433320584613615253955714196853844751776964722422578806366995692205175959898366551741075751155860341253193477885093099912928128516794282319931940122989654561267252669732533166207817869705062153418572230492782142427261167552340881906679595437292897503926296071696170794327115826110471873433603853717685476242561346611381137272352630244010552933714811767358673496381216668882352108615634202336509343566174117248255282204696361616550397160798513550512716485582315766080436716311844209662788247252417557396180540699866848293391875904576132438815746894323454689596071837158089704576067559991448502465947342245126438006751098958040182950216012879186143538245565885544600321125763311158747083295156549666021836706764373739467965779134358604820239537096482161402555297209110493094266840922795886019090271497216050223466808547575040211370469230722481390436497844001788942446945815927247921483313322670620516438938178293828605305524991508345181742510330004840136810875273479469316217364237912641170386979892100421198089329633103393549830765859048835157227740501143097848166229039735597998286719309698259375734401536676522609000430606691931610475589001758382239 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p70_1_2,cap_Hlawka330_advB1Span2Cap64p70_1_1,cap_Hlawka330_advB1Span2Cap64p70_1_5,cap_Hlawka330_advB1Span2Cap64p70_0_0,cap_Hlawka330_advB1Span2Cap64p70_1_3,cap_Hlawka330_advB1Span2Cap64p70_0_2,cap_Hlawka330_advB1Span2Cap64p70_4_6,cap_Hlawka330_advB1Span2Cap64p70_1_7,cap_Hlawka330_advB1Span2Cap64p70_1_9,cap_Hlawka330_advB1Span2Cap64p70_0_3,cap_Hlawka330_advB1Span2Cap64p70_0_4,cap_Hlawka330_advB1Span2Cap64p70_1_8,cap_Hlawka330_advB1Span2Cap64p70_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p70_4_0 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3736686603146405566499900289055204792554016825165450156746940531522936426480302398027640544740541148572739841991995987548513488261588367895686601938141976767939091344171422938747633756808569134370291654166939175751707409500544332647934953417175170 (-134493529218324603/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_4_1 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3624828889843512110251205541270404316457951857831030852379332950538147524770681922355038405831601326765480490017903885235273745128996464101772258735600381617245476739747707182753391022564567299241104868461509723699758819793104443873941766954475648 (-260934934092248553/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_4_2 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3697922387757103791646532803584401855235168419902806704887829642339490738980622287374222380902933206775835179795094023786960314616297835780679465814983469509509609819536499460526599650570431376710335883492904652784331742149855295108388833536131202 (-212957282022978651/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_4_3 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3621357224594737715759838413478803464844395221518576290372895295484309841127496982122259950778900322960810138308899449090907841159929767220625273284011225153125694893559642610731070193868083740125042863065975624513087171080148447362571774086717699 (-41709603996853371/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_4_4 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3675214386465137633841500004618614068572941921715027914979522229235170566664657147660405366202758245205107374981550911711219999766951989974081408046461417557891761277981619765417937501720515163735987205503405562014978537967902674699911505223475459 (-529123915583942180709/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_4_5 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3714554082756314575858197332944424627058549105577013518542213657190652112855397301823513362596635398502662054439647529968595855590633018906813509929725245675243556299327076478289658276033211522836395110994699866925733366378055313819906286943658114 (-1069575366312237813/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_4_6 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3427269661493295048705609398063712729647306823745830261053560628707125878479758811201784111186509536068123554361389942236171367711602946324163656907522344288508655495108076602383881802909848471241229797123464588210338685092383402177536445506097282 (-123356773065094683/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_4_7 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3619721321022583443439872772355514179061115648267905650840326791953515575928558687853840350540398779536037058466574290286749658435205059198499799619072142884708558136558718129496345674940495059162989375723120557770171832108141748880891112842506504 (-521134522201683249/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_4_8 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3540354081076387603839662875691798701940595415295322225831701822295456819808223448186431205730494853041804039598954496059631938906305830169834686690988706814859118915999006754154045996659092959078520781876459279009235988918810327793665250021241096 (-1019415901365726601167/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_4_9 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3559335834412286845203841682176056652068586965655143059244636203372821305766025782135204658231971945264632095996453669795950106442488846850433525069076069654456603514732170983785618006720512500151061572545504843781754211676246401114432556748226688 (-512440784060170011/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_4_10 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3602718900049063142018337324285433931467965025627433271226099146513029836225557011244827559708485911973618743894001306973727607476783453746059541480429873347227927099473668567017446466371681993419505979345438305062831389994247967076184488868237442 (-1037373359742670473/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_4_11 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3726847869709897082366650913171845237317556726588603399827726675858176646848452637112615070789561939024966443405363750771269838332297973073942246744300226400714157696165689115265789289216652416481131644934840268746281891354057474363155184122781826 (-1073115266759326563/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p70_4 : ChartTree 58 13 :=
  .split 2 false
    (.split 2 true
      (.split 0 false
        (.split 1 true
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.split 2 true
                  (.split 1 true
                    (.split 1 false
                      (.split 0 false
                        (.leaf leaf_Hlawka330_advB1Span2Cap64p70_4_0)
                        (.leaf leaf_Hlawka330_advB1Span2Cap64p70_4_1))
                      (.leaf leaf_Hlawka330_advB1Span2Cap64p70_4_2))
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p70_4_3))
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p70_4_4))
                (.leaf leaf_Hlawka330_advB1Span2Cap64p70_4_5))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p70_4_6))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p70_4_7))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p70_4_8))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p70_4_9))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p70_4_10))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p70_4_11)

private theorem support_Hlawka330_advB1Span2Cap64p70_4 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p70_4.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p70_4_0_valid : leaf_Hlawka330_advB1Span2Cap64p70_4_0.Valid model_Hlawka330_advB1Span2Cap64p70_4 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_4) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p70_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_4_1_valid : leaf_Hlawka330_advB1Span2Cap64p70_4_1.Valid model_Hlawka330_advB1Span2Cap64p70_4 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_4) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p70_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_4_2_valid : leaf_Hlawka330_advB1Span2Cap64p70_4_2.Valid model_Hlawka330_advB1Span2Cap64p70_4 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_4) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p70_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_4_3_valid : leaf_Hlawka330_advB1Span2Cap64p70_4_3.Valid model_Hlawka330_advB1Span2Cap64p70_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p70_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_4_4_valid : leaf_Hlawka330_advB1Span2Cap64p70_4_4.Valid model_Hlawka330_advB1Span2Cap64p70_4 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_4) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p70_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_4_5_valid : leaf_Hlawka330_advB1Span2Cap64p70_4_5.Valid model_Hlawka330_advB1Span2Cap64p70_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p70_4_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_4_6_valid : leaf_Hlawka330_advB1Span2Cap64p70_4_6.Valid model_Hlawka330_advB1Span2Cap64p70_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p70_4_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_4_7_valid : leaf_Hlawka330_advB1Span2Cap64p70_4_7.Valid model_Hlawka330_advB1Span2Cap64p70_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p70_4_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_4_8_valid : leaf_Hlawka330_advB1Span2Cap64p70_4_8.Valid model_Hlawka330_advB1Span2Cap64p70_4 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p70_4_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_4_9_valid : leaf_Hlawka330_advB1Span2Cap64p70_4_9.Valid model_Hlawka330_advB1Span2Cap64p70_4 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p70_4_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_4_10_valid : leaf_Hlawka330_advB1Span2Cap64p70_4_10.Valid model_Hlawka330_advB1Span2Cap64p70_4 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_4) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p70_4_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_4_11_valid : leaf_Hlawka330_advB1Span2Cap64p70_4_11.Valid model_Hlawka330_advB1Span2Cap64p70_4 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_4) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p70_4_11 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p70_4 : tree_Hlawka330_advB1Span2Cap64p70_4.Valid model_Hlawka330_advB1Span2Cap64p70_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p70_4_0_valid,leaf_Hlawka330_advB1Span2Cap64p70_4_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_4_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_4_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_4_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_4_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_4_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_4_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_4_8_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_4_9_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_4_10_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_4_11_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p70_4 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p70_4.orders model_Hlawka330_advB1Span2Cap64p70_4.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p70_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p70_4.orders model_Hlawka330_advB1Span2Cap64p70_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p70_4.orders model_Hlawka330_advB1Span2Cap64p70_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p70_4.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_4_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_9_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p70_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p70_4.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p70_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p70_4.signs i (model_Hlawka330_advB1Span2Cap64p70_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p70_4 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p70_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p70_4 valid_Hlawka330_advB1Span2Cap64p70_4
private def model_Hlawka330_advB1Span2Cap64p70_5 : ChartReplay 128 33 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 125044930974343017099946910055847767798176889180596902159298566340822849599432767411052336087456238002862116521794805560816772225743526972004824132706324357879422848455141948371894958521197724217787417066828575762981178704702248319458241101423137511939579048914418305090358393601419658741158958066278513930534445952367885378368995925093817799046968371460857241593921450653212196912596604141255568861461285070409804681729593509608221470127657731094885744514643259300346458048927638505521716425504279882305541002611085799744278199633360904212098899504921787479392306746722904011677445129353648258502030214918772143768183491185174805387088985985153982887049962170195118388396817170293989841126780252621130974657951103997226080586681220432596865867268673602186169224319456286472356817331977061823861532069484118872999937187845707380812435024595881573781510723 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p70_0_0,cap_Hlawka330_advB1Span2Cap64p70_0_1,cap_Hlawka330_advB1Span2Cap64p70_1_1,cap_Hlawka330_advB1Span2Cap64p70_1_3,cap_Hlawka330_advB1Span2Cap64p70_0_2,cap_Hlawka330_advB1Span2Cap64p70_1_7,cap_Hlawka330_advB1Span2Cap64p70_1_8,cap_Hlawka330_advB1Span2Cap64p70_0_3,cap_Hlawka330_advB1Span2Cap64p70_0_5,cap_Hlawka330_advB1Span2Cap64p70_2_6,cap_Hlawka330_advB1Span2Cap64p70_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p70_5_0 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3736518444157426183328769970303244194703125242155948444898079596283501649171203786496078853030576307179038178622447116813948398224188798657205022087997999486893258184436146414263948930137464090815677833387388733491424459050058739628469827121074306 (-53794992570446547/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_5_1 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3700049484361192269222219072083408538946205877751282624671236554258956826234922382735513918594086401323978200013623497418523441868386131723281180353682825092281241255324054974306389767288345177168359313254857373443955859511179529275382299197177986 (-1065398895401305341/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_5_2 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3557406225641908375874923862624755425553772175773980665276806991767190690335700469634526483821522033623144154795464544515020736628854743495865160031856902200467715949135669839592537409039331545581556801936013680735283517355151462479656620722782464 (-256081481311291774953/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_5_3 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3586794353189846079808165831501115693840783155460912889653239537933885363116909240551369061151384606878069479206268927911284607114749294869501022663475440071300675634575342215940700673704271472778673292911961211479819419846075257736733309084741762 (-1032788004973765209/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_5_4 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3342166600741322680704622574965774841306846787688264777606455822195460846568191664034405314387463149223007188798607911624985331608867774749005157259669248927464267910054372023510080768778970201738372408339478413057778180598728479777929311040536706 (-962349457586440173/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_5_5 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3439459000252050908210659378888274280359900998624323666744804068578050542044802558000959178768183707190317677859200181455625102038238974537530276324100125621220454870304788880882950272159895478061372362224081303030918486550697955539132852478566528 (-495182001268043211/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_5_6 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3628076212872324734529724937116561081239584177992304724556400376725254248499043787082717088421578083528860034159126116032326032169593124414355017668139948083414869409297018485995286205186339101971216602649574111771788106754060168802766186767786118 (-1044674791603436487/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_5_7 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3661519248556463492120486608982408415019301710883791199755700720876649286062486310553076863857626567989318324009222200398250692926392251715674442036748213855161796140238873988507111850410275965118154155744285041857078220244193226752563467162587264 (-42172177718506017/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_5_8 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3472201060918932741103810792121586187125966976161104371899682124513488652189474122713422579557507296432012956148505986071800831987402423448841074308349623161698803630662031162194332562076111697664581941902319587479563818339298811631698426001666182 (-499895899818352377/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p70_5_9 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3515693862277606787703218391087842416257402430339032197911339769440668539037142262530956542797146835552701478544081258217259266497615770853530347903527272452462365295149316539825114275802263387493152041332630909309217698155063901261475704817692800 (-506157605056161267/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p70_5 : ChartTree 33 11 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 0 true
              (.split 2 true
                (.split 1 true
                  (.split 2 false
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p70_5_0)
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p70_5_1))
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p70_5_2))
                (.leaf leaf_Hlawka330_advB1Span2Cap64p70_5_3))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p70_5_4))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p70_5_5))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p70_5_6))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p70_5_7))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p70_5_8))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p70_5_9)

private theorem support_Hlawka330_advB1Span2Cap64p70_5 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p70_5.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p70_5_0_valid : leaf_Hlawka330_advB1Span2Cap64p70_5_0.Valid model_Hlawka330_advB1Span2Cap64p70_5 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_5) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p70_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_5_1_valid : leaf_Hlawka330_advB1Span2Cap64p70_5_1.Valid model_Hlawka330_advB1Span2Cap64p70_5 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_5) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p70_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_5_2_valid : leaf_Hlawka330_advB1Span2Cap64p70_5_2.Valid model_Hlawka330_advB1Span2Cap64p70_5 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_5) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p70_5_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_5_3_valid : leaf_Hlawka330_advB1Span2Cap64p70_5_3.Valid model_Hlawka330_advB1Span2Cap64p70_5 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_5) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p70_5_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_5_4_valid : leaf_Hlawka330_advB1Span2Cap64p70_5_4.Valid model_Hlawka330_advB1Span2Cap64p70_5 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p70_5_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_5_5_valid : leaf_Hlawka330_advB1Span2Cap64p70_5_5.Valid model_Hlawka330_advB1Span2Cap64p70_5 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p70_5_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_5_6_valid : leaf_Hlawka330_advB1Span2Cap64p70_5_6.Valid model_Hlawka330_advB1Span2Cap64p70_5 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p70_5_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_5_7_valid : leaf_Hlawka330_advB1Span2Cap64p70_5_7.Valid model_Hlawka330_advB1Span2Cap64p70_5 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p70_5_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_5_8_valid : leaf_Hlawka330_advB1Span2Cap64p70_5_8.Valid model_Hlawka330_advB1Span2Cap64p70_5 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_5) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p70_5_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p70_5_9_valid : leaf_Hlawka330_advB1Span2Cap64p70_5_9.Valid model_Hlawka330_advB1Span2Cap64p70_5 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p70_5) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p70_5_9 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p70_5 : tree_Hlawka330_advB1Span2Cap64p70_5.Valid model_Hlawka330_advB1Span2Cap64p70_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p70_5_0_valid,leaf_Hlawka330_advB1Span2Cap64p70_5_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_5_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_5_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_5_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_5_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_5_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_5_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_5_8_valid⟩,leaf_Hlawka330_advB1Span2Cap64p70_5_9_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p70_5 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p70_5.orders model_Hlawka330_advB1Span2Cap64p70_5.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p70_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p70_5.orders model_Hlawka330_advB1Span2Cap64p70_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p70_5.orders model_Hlawka330_advB1Span2Cap64p70_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p70_5.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_1_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_2_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p70_0_4_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p70_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p70_5.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p70_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p70_5.signs i (model_Hlawka330_advB1Span2Cap64p70_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p70_5 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p70_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p70_5 valid_Hlawka330_advB1Span2Cap64p70_5
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p70_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p70_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p70_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p70_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p70_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p70_5 p ha hb X h

#print axioms solution
