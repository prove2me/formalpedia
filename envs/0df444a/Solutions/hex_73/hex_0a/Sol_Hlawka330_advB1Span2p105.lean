-- Prove2me | solution 1 for Hlawka330.advB1Span2p105
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:16:36.44529+00:00
-- url     : https://prove2.me/submissions/6cc2f8fc-0900-4ac3-950a-416acc1ead79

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
private def cap_adv330B1Span2p105_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_0_0_valid : cap_adv330B1Span2p105_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_0_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(5091907/50000000:ℚ),(568489/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_0_1_valid : cap_adv330B1Span2p105_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(354013/6250000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_0_2_valid : cap_adv330B1Span2p105_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(1125603/20000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_0_3_valid : cap_adv330B1Span2p105_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_0_4_valid : cap_adv330B1Span2p105_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_0_5_valid : cap_adv330B1Span2p105_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_0_6_valid : cap_adv330B1Span2p105_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_0_7_valid : cap_adv330B1Span2p105_0_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_0_7) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_0_8_valid : cap_adv330B1Span2p105_0_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_0_8) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span2p105_0 : ChartReplay 128 53 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2699124946837255132454841175427861009554565040478946243159110822107825138151826187579296329140144553214041178764113483400851527471443254353146792631837527067449075475831566592762466333198565541755911244481248912534901647045945452106360392653790454615095643793680994245634349061602543300099369457865559693273124719229146280318768715392905911313755962691090202473609182431989314710702320754580606088786945614548826287465320693482198536910152865987849743491556895892530628781685924004770057647577725773802392232346377632298802290809649493155487764416552173906595424651375350861284548263782266054746538468308830656401179056661418454272438694389041324452058307576822345472357363918717863080890953563848519294213235845340539566775704981509414037954328491552330262117457501051139300633497081730749386669741965857471946312033488431908417124392904765348994680860994901315838108245936270289325853492032447155994025275880774289501543568520301940953930544533206951445638440993466116210143119765962475389103411076563767215273988161150956087130842308748982427689821417691334454014935368253912887540799881228346532498276315980941580957655610380120802748785658249792180903987869083887377133302335855811969174196592896162676347997339535257135782514543551181908310469406763212386441551033315671882612129569250957828199989927579231429501749007865240414206570680336183562780025145992190249207 j.val
  caps := ![cap_adv330B1Span2p105_0_0,cap_adv330B1Span2p105_0_1,cap_adv330B1Span2p105_0_2,cap_adv330B1Span2p105_0_3,cap_adv330B1Span2p105_0_4,cap_adv330B1Span2p105_0_5,cap_adv330B1Span2p105_0_6,cap_adv330B1Span2p105_0_7,cap_adv330B1Span2p105_0_8]
  extra := asRow 0 0

private def leaf_adv330B1Span2p105_0_0 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3734857561578080900583345053171711270130097806683505795977461081838962127209875088258831662899034575447587691427520423662636421633761807581457312547610402225135605596277352202474315899331841493622292005433185287709900198762959289511850060678353026 (-1075421576938831299/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_0_1 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3694598721172421311659319121408208367933550330942237939482020152351435656611480938839973145608950007661361643902210384191047838383138914487249953783755551664627683804613240249357840478364606489520116432407367120247488460661975823423574408459370626 (-212765878997145009/50000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_0_2 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3696232410755408496764031465617053496070172768316829609908990911052086815163329687830272499186196605121840716334784110246190356630577685202227010519152851285123102134168059427526977242182914845713139708195165265690144919747002075123568737288626306 (-332593684781079489/78125000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_0_3 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3708959201896225884211060595843391953386993084918393160993023549838065067530646477209027688749981915882263790773292395959573436156123829106372452147401834328660432586828801336221082516218629731580239617293700238401645941703176856433324309460349056 (-533982178880497521/125000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_0_4 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3597627558466383286542769658919717245699381005144610133643654077099159408944091527592551332482726405782492519352969772023722027890872051235809261539879329198633956084827633227406913097038152675630162240036158701280221270605827865916983085680906370 (-517953670387034619/125000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_0_5 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3596306588341525498747142916011963104822734206410030960203410218679763708476452909471538075550845453780075831983946759070733364638545175616143183545877456761651592985342285870171285600740664295008730086449257035356147860830484853646558418967285890 (-517763487200926119/125000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_0_6 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3600270097795520259816721650878351051501311167127848172061257987076232145642124058733358395855345949158319915471243014552198734443835094284905199438491981886049901300130885627210062966629923218414111516556163531773658536618524065428294164972535938 (-518334127613934861/125000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_0_7 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3605405328457572824762968214334497810433011910715243502169354537258302659368521276677136570561451646210355621694324561933473206058455811665732152807419932800190462513721601664925851744245162190231436686878807228528939299766270729798543365307687040 (-20762937783103389/5000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_0_8 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3640823893652108497176786371849750044168041827609543648850130822258473368510121710188501481107387962373549568996640307091833581838348010134227343755257856373586561392715094392840160280669150820718562290215775187895040703609577367648942954389237888 (-1048345353952113759/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_0_9 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3659368423197888342791949836529800096493822192345227550776862670702533929755131432094746029267657414047043953686607352435963458338881155278583017436247841202663343165201101547198420650062523542834620298552890955764644284043679954749676072006705282 (-210737021880196089/50000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_0_10 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3535444937778698957282512488112267920327821050125950094400441511991474810641470115011922547233748377519745154505723127428785953079188644797896129987308002751098072875150437480870897573784090561045994240515728037467840678214944650168041881002184834 (-509001183375897801/125000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_0_11 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3542630739160451058179012013461394265604531204104509192557129109180214037065607168270670097239058007216799056780273668855921206840976859200739695259339626854017968939250283180740568191773836448664715986829768234812050623924449044625541962631458946 (-8160571718576757/2000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_0_12 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3551952545196822656366126561767135550797578565427761330101757472162352925253513325868371088042680330610277503469547567551909535951902604265531366506238144694150611690931386813249528080237680546927267679379842751521709879102581614947784830400327810 (-511377804479687361/125000000000000000:ℚ) true)

private def tree_adv330B1Span2p105_0 : ChartTree 53 9 :=
  .split 0 true
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 0 false
            (.split 2 false
              (.split 2 true
                (.split 0 true
                  (.split 1 true
                    (.split 0 false
                      (.split 2 false
                        (.split 1 false
                          (.leaf leaf_adv330B1Span2p105_0_0)
                          (.leaf leaf_adv330B1Span2p105_0_1))
                        (.leaf leaf_adv330B1Span2p105_0_2))
                      (.leaf leaf_adv330B1Span2p105_0_3))
                    (.leaf leaf_adv330B1Span2p105_0_4))
                  (.leaf leaf_adv330B1Span2p105_0_5))
                (.leaf leaf_adv330B1Span2p105_0_6))
              (.leaf leaf_adv330B1Span2p105_0_7))
            (.leaf leaf_adv330B1Span2p105_0_8))
          (.leaf leaf_adv330B1Span2p105_0_9))
        (.leaf leaf_adv330B1Span2p105_0_10))
      (.leaf leaf_adv330B1Span2p105_0_11))
    (.leaf leaf_adv330B1Span2p105_0_12)

private theorem support_adv330B1Span2p105_0 : ∀ j, ((model_adv330B1Span2p105_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p105_0_0_valid : leaf_adv330B1Span2p105_0_0.Valid model_adv330B1Span2p105_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_adv330B1Span2p105_0_0 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_0_1_valid : leaf_adv330B1Span2p105_0_1.Valid model_adv330B1Span2p105_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv330B1Span2p105_0_1 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_0_2_valid : leaf_adv330B1Span2p105_0_2.Valid model_adv330B1Span2p105_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_adv330B1Span2p105_0_2 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_0_3_valid : leaf_adv330B1Span2p105_0_3.Valid model_adv330B1Span2p105_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv330B1Span2p105_0_3 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_0_4_valid : leaf_adv330B1Span2p105_0_4.Valid model_adv330B1Span2p105_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv330B1Span2p105_0_4 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_0_5_valid : leaf_adv330B1Span2p105_0_5.Valid model_adv330B1Span2p105_0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) leaf_adv330B1Span2p105_0_5 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_0_6_valid : leaf_adv330B1Span2p105_0_6.Valid model_adv330B1Span2p105_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_adv330B1Span2p105_0_6 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_0_7_valid : leaf_adv330B1Span2p105_0_7.Valid model_adv330B1Span2p105_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_adv330B1Span2p105_0_7 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_0_8_valid : leaf_adv330B1Span2p105_0_8.Valid model_adv330B1Span2p105_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B1Span2p105_0_8 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_0_9_valid : leaf_adv330B1Span2p105_0_9.Valid model_adv330B1Span2p105_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B1Span2p105_0_9 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_0_10_valid : leaf_adv330B1Span2p105_0_10.Valid model_adv330B1Span2p105_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv330B1Span2p105_0_10 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_0_11_valid : leaf_adv330B1Span2p105_0_11.Valid model_adv330B1Span2p105_0 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv330B1Span2p105_0_11 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_0_12_valid : leaf_adv330B1Span2p105_0_12.Valid model_adv330B1Span2p105_0 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_0) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B1Span2p105_0_12 (by decide +kernel)

private theorem valid_adv330B1Span2p105_0 : tree_adv330B1Span2p105_0.Valid model_adv330B1Span2p105_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B1Span2p105_0_0_valid,leaf_adv330B1Span2p105_0_1_valid⟩,leaf_adv330B1Span2p105_0_2_valid⟩,leaf_adv330B1Span2p105_0_3_valid⟩,leaf_adv330B1Span2p105_0_4_valid⟩,leaf_adv330B1Span2p105_0_5_valid⟩,leaf_adv330B1Span2p105_0_6_valid⟩,leaf_adv330B1Span2p105_0_7_valid⟩,leaf_adv330B1Span2p105_0_8_valid⟩,leaf_adv330B1Span2p105_0_9_valid⟩,leaf_adv330B1Span2p105_0_10_valid⟩,leaf_adv330B1Span2p105_0_11_valid⟩,leaf_adv330B1Span2p105_0_12_valid⟩

theorem middlePrimal_replay_adv330B1Span2p105_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p105_0.orders model_adv330B1Span2p105_0.signs := by
    simpa only [model_adv330B1Span2p105_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p105_0.orders model_adv330B1Span2p105_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p105_0.orders model_adv330B1Span2p105_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p105_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span2p105_0_0_valid
    · exact cap_adv330B1Span2p105_0_1_valid
    · exact cap_adv330B1Span2p105_0_2_valid
    · exact cap_adv330B1Span2p105_0_3_valid
    · exact cap_adv330B1Span2p105_0_4_valid
    · exact cap_adv330B1Span2p105_0_5_valid
    · exact cap_adv330B1Span2p105_0_6_valid
    · exact cap_adv330B1Span2p105_0_7_valid
    · exact cap_adv330B1Span2p105_0_8_valid
  have hExtra : model_adv330B1Span2p105_0.extra.eval (chartPoint p X)≤model_adv330B1Span2p105_0.extra.bound := by
    simp only [model_adv330B1Span2p105_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p105_0.signs i (model_adv330B1Span2p105_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p105_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p105_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p105_0 valid_adv330B1Span2p105_0
private def cap_adv330B1Span2p105_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(568489/50000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_1_1_valid : cap_adv330B1Span2p105_1_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_1_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_1_2_valid : cap_adv330B1Span2p105_1_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_1_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_1_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(5091907/50000000:ℚ),(1125603/20000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_1_6_valid : cap_adv330B1Span2p105_1_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_1_6) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_1_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_1_8_valid : cap_adv330B1Span2p105_1_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_1_8) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_1_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_1_10_valid : cap_adv330B1Span2p105_1_10.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_1_10) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_1_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_1_13_valid : cap_adv330B1Span2p105_1_13.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_1_13) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_1_15 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3620062366633/5000000000000:ℚ),(9632677/25000000:ℚ),(13825311/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_1_15_valid : cap_adv330B1Span2p105_1_15.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_1_15) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(3814654702979/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3814654702979/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_1_16 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2909255266633/5000000000000:ℚ),(17161367/50000000:ℚ),(24705397/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_1_16_valid : cap_adv330B1Span2p105_1_16.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_1_16) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(3814654702979/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3814654702979/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_1_17 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3620062366633/5000000000000:ℚ),(13825311/50000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_1_17_valid : cap_adv330B1Span2p105_1_17.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_1_17) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p105_1_18 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909255266633/5000000000000:ℚ),(24705397/50000000:ℚ),(17161367/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p105_1_18_valid : cap_adv330B1Span2p105_1_18.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p105_1_18) (p:=(67/20:ℚ)) (caps:=![⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span2p105_1 : ChartReplay 128 177 19 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 11329083796534436379121838268741627576058907978248345118593559373900268800886149560462402650440048477094199768809038880870780540341614079834021377771759303643008187959778737190311431494950489245201364305362555392004047360713604573427985945547584531865454883140272177619301420885190586049881114586066037629920152803333271227143828256957139800436357974966791753211803683893595605950005024095560225210120773999240756055091675313859018197362301900085463772928551572287560354064470442421828815538404738699544207436769916329815456583943203502318640707365000689165058189056569000211998496190391205584114347198024670729788014084788568309630539386518125185850345262806319253951535806228552766747097632873729627201954942936388784025432700192943255721684340977192238636423895129860986846561704376447243851202703956875184990026329960611578432349991651980158367192983148932908188128999231248062339628308899674201095480258531012848577037558845543429540836027810300846751343005666158076783821336746885066318528230006931873490599083444727560781951947368638658694577402746190094105718623234280158021487357383762517196514929928459683602105001640073149333730339220565470366768395421491554945971885786763239576017302510085233890074090863680264828810055525992471823132479537910070126387982404425230698562353762870037101963871868420402318563444490643835300805891165828143788987951571392948987390208932541438327212288337599806074494372348397389510497865535614122397400358140984248693848412883156196580063145978932967574072489188996263501826084723722428020807812004868246020583212371379088449117190785094732241389811259297227335916226464393251265547710764418966501232868489817911607904795629950682041127669449939041179260861662296783058159157584298736565689233351667291630383708195226511509499187556187859957339491971722098298596273654352619624038965273393125701103503990756897911816130003479158833682351759154634544907786836750418322244896443305510163972205012058724065088415511150668245448494639412845643488884040310724403171822056216414547039168047120416427887207753327474164462041606361846777658410284990095586245326041662677238482412248837312524891315127525474667339605009612323463192824234218807790514820528584146546155881213351137161471755327784443281539794847000810570329847875651723274980755654499333283948312542649341897115352676987809220648476981345611482606916061692606466681141333454168180415507601992029421858146450377212047422129497164183418244333025819173191202594352313971927258209276917828486326324598131242262656625910964347682583965941828575737409850010337249025252743642795350431676329070097720266350434935181972194565143030188077656789998563194607677705562440168620235388580117786173255799647199452680138623944485682624031207852033452726130379835908369456466988693676128883445682436566651984657887802311283113279631494636515172067843922473067548770822847073114033028583008515314193010731249616077385044719063827442092244138173423867773315027814314976748375021545498660390705047365110048632710995325527143847079824414514810975875266324809413550421065199287920488322007440826879710287626277403350427204619173234881337105467162344220582575832825282160279462318152741768404130379874611842225718583870968316082570513336867854516045572769137886468496635831268010179979111777215152954175887025342415211253957469037844847206675798071423415366253368848926892062841610246080116186137037707228810996470323545491064239675869696919234697833141527494936766238387880880333923429432230451406953838135028197101238583801245460859745481703430389623585866407883685872440028797314158679390392814914535276516338761048468539436668876574050337601394389768501931254426445059333830233908185680108255023108673129805466740202145218668052110468783784833303085450989458062416182614707535088686263155797754932915405691608913236453899930019262703901173026099979020506241169418655154043324366307451694079461004980116956902297761036479128611695884702452319991473066351075424865079362119101574891780003989582318658325820630740274768239232338610165218864600230276130322633624878969277420595964775718900471174484884780636301111553758790333728854652918214988151187394200501936347054939800483751603134469942736248215074192187682999844592575203750022341304799429183037810258860786945854350839930472790156168617074057904029608828703533903606616051473807916886599536517434390054746924826505199616822057903375156334519850920257555258376699138921131448512790973533969500717616710612650920324972520244710318502162370104955810011520112171056747093439346520373776046298653724238371196481985970905481897277803573098636419621642863368 j.val
  caps := ![cap_adv330B1Span2p105_0_0,cap_adv330B1Span2p105_1_1,cap_adv330B1Span2p105_1_2,cap_adv330B1Span2p105_0_1,cap_adv330B1Span2p105_0_2,cap_adv330B1Span2p105_0_3,cap_adv330B1Span2p105_1_6,cap_adv330B1Span2p105_0_4,cap_adv330B1Span2p105_1_8,cap_adv330B1Span2p105_0_5,cap_adv330B1Span2p105_1_10,cap_adv330B1Span2p105_0_6,cap_adv330B1Span2p105_0_7,cap_adv330B1Span2p105_1_13,cap_adv330B1Span2p105_0_8,cap_adv330B1Span2p105_1_15,cap_adv330B1Span2p105_1_16,cap_adv330B1Span2p105_1_17,cap_adv330B1Span2p105_1_18]
  extra := asRow 0 0

private def leaf_adv330B1Span2p105_1_0 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3736510838453463740875330186644286193344555773784416406018211891621537038257741233924942487730911898768996598945076928858222029835425264315964111787884643844458915417832320025720847738540275548422246042153690494534597205685755273963857929841410304 (-537948814759709007/125000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_1 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3659635951230077032184205087525635330202568022661739742884129216299320195356818817672960012102285012529637021151646551973510385497354793220025127426221024824618491713452777650406622381264741496151930981395168069396731084101634134305213049845497986 (-1053762149756815371/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_2 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3702734792751652327875883567060217852116842639203038015729284134325571715615118931820373415991111518187929875161620793686884214432671501793316744448800131347891488131030932730052306114352922748459352325179869604402109968448038467043818297673384194 (-1066172118525716049/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_3 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3721776375888927759177114150268905073513863272125592322991686464872146621746196904572251461250828376028954190194908491710885347434907339005329601668082923577479026451479415494305441460277734670339314507954263638707933221338414903996119835826716930 (-1714647932053161/400000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_4 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3637243560605622653706557000810707829624474838806536064134955066138392531447320337159889000215779751817070891833805670775781948969741809830968176653079393403564374392733655701987905562431730373201252938516146173291088211383143993892010304595296514 (-1047314471084055261/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_5 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3702499354538922607760229180343780209400611474368452455841724037740130621026256196473940140447017286611277391444446643211505527139326992138972065771311494882129459782669550926912756267193060179367702021206887805565348974567024271714015163148947584 (-266526074521009953/62500000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_6 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3685272330876126578535205534972435647432847200701071317080318146683770905526818297132197535578117409499585917043178864175244407930500903071051267829836620994994116832253091082098166447500707596265395277787019470820727841080825506516732207992144135 (-1061143931270309547/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_7 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3467936969876830965631945300396385715673393551319885953837898977191360804486053087371388915353535455734201587245795799347565163294109856260205949589193437311202000897263346162385349583669064760266232585435366913830871343281627963661108960737886471 (-39942560945838399/10000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_8 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3633291225285189658923093838296702112684789895570561117022196673849573226912393298980300627521030685589291192219626880581161650345344529493404717261541551167256274288009034561495271377911730072169719200876255732348880715403821581595188604248260871 (-41847056442643113/10000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_9 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3655728911523311453773435568152717971853477420316471384671825168805441901008443693960164467565220676130947087837911604288528019334337492520407380578266369176841529469590880047784894219904166007849693221090929822730136690978080955181462483038261378 (-1052637143035088841/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_10 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3689228495095471708502424587955111829091346038510472600638409016227104831983132487407420371855505017386503133394605028956840921602327824740460538372363131057961883570503047744232623582194897355309948721101215678703920670911795974717438208036569354 (-212456615516769417/50000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_11 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3659795488684769874507466168185669315847267720242361158288956946260286027497206321005359502743628687161528927916361437395765307894203150122119249813435023511252332580947031301072537791818420962518355298066885806201470546700462189869620033434599552 (-1053808077614541489/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_12 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3098409649302643160557259400437962175017802772667556432577971372390328190761345141500189354943712747969516108486848175806770950916132985104708499993188681171820096862199316210455734405101020777818396209587994260169300458467225600412942077677035789 (-534139626889320944409/125000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_13 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3598886745270011373802290248504520095841439054192473860582792587702131733168574207128754697450081816595423299184084528627260003155949356533184857241984433135684028710546623538332954300600799124832374352556757045276121921148856728059679861770092813 (-64766869250017897347/15625000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_14 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3732466375136745427336326345708626950334868820914831820447599991136053158946571179113510197655507707892332613331608286950700549238636215100054849017319413589424329943514783442629844703148908388114713896591520767807014283239364551613044781218267399 (-537366532871262783/125000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_15 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3657319649716455156051116047844276594005464258723022454447444298867766918090961340293563967495655211166550145100777125887022189611409512426590392734942523989002182235647540944124549052977199062002438843919688190189964760545464931448285222409486465 (-211569120917182859283/50000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_16 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3655477089790743986579109489166731894933773085120738905920445077710374049139794028354121344314073609303870846982428738736485330757256602276293559716792509586649345288837201745402085537057825808889348800569253223573224558743986213626462849227817223 (-42102585286342863543/10000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_17 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3207133135352769022167526959371481058563332822167777956068762469140966677311437204362606150577846174732432325223414113817336303983784481123265507101229515247785055126562382841260959941796176765041274075266458446934718979024547927227267048610009217 (-1304355720441249/312500000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_18 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3597690305524073854109004003374560376401444880360077200011108695170393321217291547311914621284660686123071714433628571952637990864133185068582490160836846386742226905883784794946828622120718960662772337674721922819291406643166737904138413509443847 (-258981347966590767/62500000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_19 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3593081353110522321669814875901423345652418137736982633880674214484941526477306934120908860630665827398088138482831759537690459445403024195701337137454622974290417218531006496756341067843206326758291577598530378612415051019566401585290069837766785 (-258649576587015639/62500000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_20 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 2806383332088316284001245925884604911054954851102984542755202194176424154186722449861709251934047380327789741976717283249649016735763276013872693507469940786034103269697762643087726956752945767887263623470723578111410390848279890659593471505309827 (-2144856161499078072333/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_21 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3662076496606373924687878000067782247064728292622999936987637418248528299252782323939391319822393588758530069382704154893629551316054687577463957345429209527182885464615368282807963337431728960255330318736679870693517732488974352157948229950095491 (-263616220753790247/62500000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_22 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 3219979612143270607007018359847470502464974231968458658112796308736895537955298691121284363375432328327416335615161505728739889050062981964946431705555004831844291416779312756010558455022618151096947224069270719940401666665666581937294318007378051 (-266198954803052767203/62500000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_23 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 2698282992824488207315978031711658883875396577059075864286389886698923731131267424770474540696503515903752620632389785156744524375128848221666511458820249773229696999778698059081034441096648420263825726154926458990748111699423356814604719439286544 (-2140238818996789193379/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_24 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 2405759543877873202693822093184215030790394268468818832506855984783053923886223434988628225422088647369971989437816906957003995959165598230778566518965251126053973174527667283406044483901271434816977681677564817912725524055099895402692778229522705 (-134438652335263186191/31250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_25 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 1845092183050888744334913348613610686568390468044015554533323404083736339512843737481829171785895859407440348426682901458229828536664726912293688986732156115254861187149907639358983115698059675690405617763680418370265705065386614050688580985721106 (-134504262023447233047/31250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_26 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 1686643932887414679810238651409554812911014929965923515728570334384427814808540371552846719458387584940008646048326536153929467276206686397969687644099097599967862658883959702855084117917465162750033598293205035933084279424213909038824812163105037 (-538050022096242820653/125000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_27 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 2599179914832056525659162810223341272746943772455661552419281113338335565138722712561584046744594207855671654043635479532976161826900204599457130439696085168012262319810821526493034173464958162167556571862263292965667977363800082464575983800811789 (-1076019732660860913/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_28 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 2571090278907197307075410318907832596342119269025265279024767787790442651123363307753961140779644873335226597587000811649077480736829537917959895522384213687898383520317500135743087247995893820336253203373858109804028265527487805287568515850043665 (-265357827373842861/62500000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_29 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 2191012205980339170176944960826129275758673705980531180076966928677716004177659960457466582607371641681516846918514283091855706829222762516384692902821279948006014012345181312537545308213567987682707161677198364230135725141096256994221906092425345 (-1074275280165468690561/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p105_1_30 : ReplayLeaf 177 19 := (decodeReplayLeaf 16 2025557305229134222830801984340088253716677884141539497655711534207923019949446132821054925247442588595830968346749973399674028806309870811653967547990002520334457876026446521853193783049093969055374638814220980321877256973121218318346560514990349 (-267699948602125100469/62500000000000000000:ℚ) true)

private def tree_adv330B1Span2p105_1 : ChartTree 177 19 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 1 true
                (.split 0 false
                  (.split 2 true
                    (.split 2 false
                      (.split 1 false
                        (.split 0 true
                          (.leaf leaf_adv330B1Span2p105_1_0)
                          (.leaf leaf_adv330B1Span2p105_1_1))
                        (.leaf leaf_adv330B1Span2p105_1_2))
                      (.leaf leaf_adv330B1Span2p105_1_3))
                    (.leaf leaf_adv330B1Span2p105_1_4))
                  (.leaf leaf_adv330B1Span2p105_1_5))
                (.leaf leaf_adv330B1Span2p105_1_6))
              (.leaf leaf_adv330B1Span2p105_1_7))
            (.leaf leaf_adv330B1Span2p105_1_8))
          (.leaf leaf_adv330B1Span2p105_1_9))
        (.leaf leaf_adv330B1Span2p105_1_10))
      (.split 0 true
        (.leaf leaf_adv330B1Span2p105_1_11)
        (.split 2 true
          (.leaf leaf_adv330B1Span2p105_1_12)
          (.leaf leaf_adv330B1Span2p105_1_13))))
    (.split 0 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.leaf leaf_adv330B1Span2p105_1_14)
            (.leaf leaf_adv330B1Span2p105_1_15))
          (.split 0 true
            (.leaf leaf_adv330B1Span2p105_1_16)
            (.leaf leaf_adv330B1Span2p105_1_17)))
        (.split 0 true
          (.leaf leaf_adv330B1Span2p105_1_18)
          (.leaf leaf_adv330B1Span2p105_1_19)))
      (.split 0 true
        (.split 2 true
          (.leaf leaf_adv330B1Span2p105_1_20)
          (.leaf leaf_adv330B1Span2p105_1_21))
        (.split 2 true
          (.split 1 true
            (.split 1 false
              (.split 0 true
                (.leaf leaf_adv330B1Span2p105_1_22)
                (.leaf leaf_adv330B1Span2p105_1_23))
              (.split 0 false
                (.leaf leaf_adv330B1Span2p105_1_24)
                (.leaf leaf_adv330B1Span2p105_1_25)))
            (.leaf leaf_adv330B1Span2p105_1_26))
          (.split 1 true
            (.split 1 false
              (.leaf leaf_adv330B1Span2p105_1_27)
              (.split 0 false
                (.leaf leaf_adv330B1Span2p105_1_28)
                (.leaf leaf_adv330B1Span2p105_1_29)))
            (.leaf leaf_adv330B1Span2p105_1_30)))))

private def supportIndex_adv330B1Span2p105_1 {n : ℕ} (start : ℕ) (h : start+n≤177)
    (j : Fin n) : Fin 177 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv330B1Span2p105_1_through64 : ∀ j : Fin 64, ((model_adv330B1Span2p105_1.support (supportIndex_adv330B1Span2p105_1 0 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_adv330B1Span2p105_1_through128 : ∀ j : Fin 64, ((model_adv330B1Span2p105_1.support (supportIndex_adv330B1Span2p105_1 64 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_adv330B1Span2p105_1_through177 : ∀ j : Fin 49, ((model_adv330B1Span2p105_1.support (supportIndex_adv330B1Span2p105_1 128 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_adv330B1Span2p105_1 : ∀ j, ((model_adv330B1Span2p105_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv330B1Span2p105_1 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv330B1Span2p105_1_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv330B1Span2p105_1 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv330B1Span2p105_1_through128 a
    rwa [hEq] at hValid
  by_cases ht177 : j.val<177
  · let a : Fin 49 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv330B1Span2p105_1 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv330B1Span2p105_1_through177 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv330B1Span2p105_1_0_valid : leaf_adv330B1Span2p105_1_0.Valid model_adv330B1Span2p105_1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_adv330B1Span2p105_1_0 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_1_valid : leaf_adv330B1Span2p105_1_1.Valid model_adv330B1Span2p105_1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv330B1Span2p105_1_1 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_2_valid : leaf_adv330B1Span2p105_1_2.Valid model_adv330B1Span2p105_1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B1Span2p105_1_2 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_3_valid : leaf_adv330B1Span2p105_1_3.Valid model_adv330B1Span2p105_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B1Span2p105_1_3 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_4_valid : leaf_adv330B1Span2p105_1_4.Valid model_adv330B1Span2p105_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_adv330B1Span2p105_1_4 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_5_valid : leaf_adv330B1Span2p105_1_5.Valid model_adv330B1Span2p105_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv330B1Span2p105_1_5 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_6_valid : leaf_adv330B1Span2p105_1_6.Valid model_adv330B1Span2p105_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv330B1Span2p105_1_6 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_7_valid : leaf_adv330B1Span2p105_1_7.Valid model_adv330B1Span2p105_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_adv330B1Span2p105_1_7 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_8_valid : leaf_adv330B1Span2p105_1_8.Valid model_adv330B1Span2p105_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv330B1Span2p105_1_8 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_9_valid : leaf_adv330B1Span2p105_1_9.Valid model_adv330B1Span2p105_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B1Span2p105_1_9 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_10_valid : leaf_adv330B1Span2p105_1_10.Valid model_adv330B1Span2p105_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv330B1Span2p105_1_10 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_11_valid : leaf_adv330B1Span2p105_1_11.Valid model_adv330B1Span2p105_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_adv330B1Span2p105_1_11 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_12_valid : leaf_adv330B1Span2p105_1_12.Valid model_adv330B1Span2p105_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_adv330B1Span2p105_1_12 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_13_valid : leaf_adv330B1Span2p105_1_13.Valid model_adv330B1Span2p105_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv330B1Span2p105_1_13 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_14_valid : leaf_adv330B1Span2p105_1_14.Valid model_adv330B1Span2p105_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) leaf_adv330B1Span2p105_1_14 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_15_valid : leaf_adv330B1Span2p105_1_15.Valid model_adv330B1Span2p105_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv330B1Span2p105_1_15 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_16_valid : leaf_adv330B1Span2p105_1_16.Valid model_adv330B1Span2p105_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false) leaf_adv330B1Span2p105_1_16 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_17_valid : leaf_adv330B1Span2p105_1_17.Valid model_adv330B1Span2p105_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_adv330B1Span2p105_1_17 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_18_valid : leaf_adv330B1Span2p105_1_18.Valid model_adv330B1Span2p105_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_adv330B1Span2p105_1_18 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_19_valid : leaf_adv330B1Span2p105_1_19.Valid model_adv330B1Span2p105_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_adv330B1Span2p105_1_19 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_20_valid : leaf_adv330B1Span2p105_1_20.Valid model_adv330B1Span2p105_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 2 true false) leaf_adv330B1Span2p105_1_20 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_21_valid : leaf_adv330B1Span2p105_1_21.Valid model_adv330B1Span2p105_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 2 true true) leaf_adv330B1Span2p105_1_21 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_22_valid : leaf_adv330B1Span2p105_1_22.Valid model_adv330B1Span2p105_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 true false) leaf_adv330B1Span2p105_1_22 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_23_valid : leaf_adv330B1Span2p105_1_23.Valid model_adv330B1Span2p105_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv330B1Span2p105_1_23 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_24_valid : leaf_adv330B1Span2p105_1_24.Valid model_adv330B1Span2p105_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B1Span2p105_1_24 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_25_valid : leaf_adv330B1Span2p105_1_25.Valid model_adv330B1Span2p105_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B1Span2p105_1_25 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_26_valid : leaf_adv330B1Span2p105_1_26.Valid model_adv330B1Span2p105_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_adv330B1Span2p105_1_26 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_27_valid : leaf_adv330B1Span2p105_1_27.Valid model_adv330B1Span2p105_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false) leaf_adv330B1Span2p105_1_27 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_28_valid : leaf_adv330B1Span2p105_1_28.Valid model_adv330B1Span2p105_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B1Span2p105_1_28 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_29_valid : leaf_adv330B1Span2p105_1_29.Valid model_adv330B1Span2p105_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B1Span2p105_1_29 (by decide +kernel)
private theorem leaf_adv330B1Span2p105_1_30_valid : leaf_adv330B1Span2p105_1_30.Valid model_adv330B1Span2p105_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p105_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true) leaf_adv330B1Span2p105_1_30 (by decide +kernel)

private theorem valid_adv330B1Span2p105_1 : tree_adv330B1Span2p105_1.Valid model_adv330B1Span2p105_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B1Span2p105_1_0_valid,leaf_adv330B1Span2p105_1_1_valid⟩,leaf_adv330B1Span2p105_1_2_valid⟩,leaf_adv330B1Span2p105_1_3_valid⟩,leaf_adv330B1Span2p105_1_4_valid⟩,leaf_adv330B1Span2p105_1_5_valid⟩,leaf_adv330B1Span2p105_1_6_valid⟩,leaf_adv330B1Span2p105_1_7_valid⟩,leaf_adv330B1Span2p105_1_8_valid⟩,leaf_adv330B1Span2p105_1_9_valid⟩,leaf_adv330B1Span2p105_1_10_valid⟩,⟨leaf_adv330B1Span2p105_1_11_valid,⟨leaf_adv330B1Span2p105_1_12_valid,leaf_adv330B1Span2p105_1_13_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv330B1Span2p105_1_14_valid,leaf_adv330B1Span2p105_1_15_valid⟩,⟨leaf_adv330B1Span2p105_1_16_valid,leaf_adv330B1Span2p105_1_17_valid⟩⟩,⟨leaf_adv330B1Span2p105_1_18_valid,leaf_adv330B1Span2p105_1_19_valid⟩⟩,⟨⟨leaf_adv330B1Span2p105_1_20_valid,leaf_adv330B1Span2p105_1_21_valid⟩,⟨⟨⟨⟨leaf_adv330B1Span2p105_1_22_valid,leaf_adv330B1Span2p105_1_23_valid⟩,⟨leaf_adv330B1Span2p105_1_24_valid,leaf_adv330B1Span2p105_1_25_valid⟩⟩,leaf_adv330B1Span2p105_1_26_valid⟩,⟨⟨leaf_adv330B1Span2p105_1_27_valid,⟨leaf_adv330B1Span2p105_1_28_valid,leaf_adv330B1Span2p105_1_29_valid⟩⟩,leaf_adv330B1Span2p105_1_30_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B1Span2p105_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p105_1.orders model_adv330B1Span2p105_1.signs := by
    simpa only [model_adv330B1Span2p105_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p105_1.orders model_adv330B1Span2p105_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p105_1.orders model_adv330B1Span2p105_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p105_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span2p105_0_0_valid
    · exact cap_adv330B1Span2p105_1_1_valid
    · exact cap_adv330B1Span2p105_1_2_valid
    · exact cap_adv330B1Span2p105_0_1_valid
    · exact cap_adv330B1Span2p105_0_2_valid
    · exact cap_adv330B1Span2p105_0_3_valid
    · exact cap_adv330B1Span2p105_1_6_valid
    · exact cap_adv330B1Span2p105_0_4_valid
    · exact cap_adv330B1Span2p105_1_8_valid
    · exact cap_adv330B1Span2p105_0_5_valid
    · exact cap_adv330B1Span2p105_1_10_valid
    · exact cap_adv330B1Span2p105_0_6_valid
    · exact cap_adv330B1Span2p105_0_7_valid
    · exact cap_adv330B1Span2p105_1_13_valid
    · exact cap_adv330B1Span2p105_0_8_valid
    · exact cap_adv330B1Span2p105_1_15_valid
    · exact cap_adv330B1Span2p105_1_16_valid
    · exact cap_adv330B1Span2p105_1_17_valid
    · exact cap_adv330B1Span2p105_1_18_valid
  have hExtra : model_adv330B1Span2p105_1.extra.eval (chartPoint p X)≤model_adv330B1Span2p105_1.extra.bound := by
    simp only [model_adv330B1Span2p105_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p105_1.signs i (model_adv330B1Span2p105_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p105_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p105_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p105_1 valid_adv330B1Span2p105_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![true,false,true],![true,true,true]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B1Span2p105_0 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p105_1 p ha hb X h

#print axioms solution
