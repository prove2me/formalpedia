-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p61
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:46:36.400903+00:00
-- url     : https://prove2.me/submissions/21d0d6f1-68cc-44d5-9396-6e37d173c9cb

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
private def cap_Hlawka330_advB1Span2Cap64p61_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p61_0_0_valid : cap_Hlawka330_advB1Span2Cap64p61_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p61_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p61_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p61_0_1_valid : cap_Hlawka330_advB1Span2Cap64p61_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p61_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p61_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p61_0_2_valid : cap_Hlawka330_advB1Span2Cap64p61_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p61_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p61_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p61_0_3_valid : cap_Hlawka330_advB1Span2Cap64p61_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p61_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p61_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p61_0_4_valid : cap_Hlawka330_advB1Span2Cap64p61_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p61_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p61_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p61_0_5_valid : cap_Hlawka330_advB1Span2Cap64p61_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p61_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p61_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p61_0_6_valid : cap_Hlawka330_advB1Span2Cap64p61_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p61_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p61_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p61_0_7_valid : cap_Hlawka330_advB1Span2Cap64p61_0_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p61_0_7) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p61_0 : ChartReplay 128 45 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 7016439970528421043381294602229344985409253102881373645600400299433053762015828031604908537683776479347102711740207674697011311068062821194044107841509250538094969143862936104324842063044540621434265170183932659427543692347926692946744791292787597034013915909753353552321300094655078428375567686977159530439572927435215314783779849870362616862292917361678637438412587568571915769074697292388150849700032450150267679156623518954473773046436277405328853612819484930431327374615698845228661112196612528800417314031764926938997901829862522679085894629782904912121909862481894826814415959918382171537735927326869240262897897914786396737942447675203183074702286932996884278865294604092253923667573052468167643112332279453826395515156959046631417332630756745561875669239927951099958144776460178960357095411169261294110738715221088640215120142774115264854146345410777830131172804182767726324543872459924884270693889315631998284807748906671433796991368567880632487735538830894884674515403315731643674630508099153858374137959358424339908319253101400375895816782429063091496619380339516773172863999378988575964386554697870647962519740610742092856788230378761177471736237027377 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p61_0_0,cap_Hlawka330_advB1Span2Cap64p61_0_1,cap_Hlawka330_advB1Span2Cap64p61_0_2,cap_Hlawka330_advB1Span2Cap64p61_0_3,cap_Hlawka330_advB1Span2Cap64p61_0_4,cap_Hlawka330_advB1Span2Cap64p61_0_5,cap_Hlawka330_advB1Span2Cap64p61_0_6,cap_Hlawka330_advB1Span2Cap64p61_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p61_0_0 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 1982030642859667219237763080243186764393075583306612979571391646377415934082564715381569731588596959977207063339370544433974793720270012452654281111505229743982328005812891718817570998855999060802223581772431979483969572595123462580412887379267840 (-1071684769444120896933/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_0_1 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 2357778100881683658885170170152133414586587996742516639770852033725189145695422814389823488063615338147677858547113110335201941368762081981020778352422964294458531424253139961575238993271534489097618423453372521415570686798235708751033040101327106 (-2110057266388584795531/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_0_2 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 1674724857088641883877978468440855447567693962222622712404601896611440953146121742709449333996613521965751659905551663853886231138239898613867012132355295435711522369297653968306454381731655636480240114840126620374624429452504251752643936212492548 (-536514490341301944033/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_0_3 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 2231264196043046487997630555563793824812624849789624999579271659245486604383458996494581623136982987535855969104675318480569375250661607366504848255499348114419040328479354759167514884356395006876610515389608874483597543849113896877020990778581121 (-1026756787978008847047/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_0_4 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 1319027154729834434797840683536228325271415930638028323669781985148762310736322965983968342266800634738443234510477147708699360023690502174168734332757402956229159820175914879109685090447533949939612450770726045904195992011540663695397055578681604 (-67167342215295582729/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_0_5 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 2288204715509230855819785875221315011269952078976867412328193135745807699489640845122583623085682327594226322650163196805079323743174433130693966865064142325496760439411878165894686093248343056558851582261897811722973349838055704923061825209872513 (-131054719387691740983/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_0_6 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 1687680001676855304209621961481463783648384725674261740872069102356907728325790722182051237017057562688085066635713972972821566239898462562100883548919035186743153520584071535162119806952867557135758934389454961634254944635258453070973204781736198 (-429365476974595100793/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_0_7 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 2149095660720961868434147587857691800620653040678873230812044144694453627929738795451444598917355443025641281304133975827617304867265671765641747482826328788734260719708498047884878310555336778768136239250879332853144098227514819226107579397603458 (-1039110057427584338427/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_0_8 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 2608048842872551509410219181060396578126068901880088948663349453874603051447852905082735633929330239741032504578064532345351533408321231413566105119134788974320186073934173884511573571847300800564089907350760472888769751578870557051484277844967554 (-416669565987490404009/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_0_9 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 1916782532771123761040578085287627467295745695312123024212721872276375242065649561586523557734627757697326221302468248109471074012346434874150939235616765447021367217195143972232370174290047336862897942057195412625780106876977982036615982004220034 (-534269605776446053557/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_0_10 : ReplayLeaf 45 8 := (decodeReplayLeaf 16 3359824805306157238657171817620310539390260633490437769254542098654707387054222530282195267376039599925629609178502723239948152496884998464568506042659666368535774454473977315089500741663698050118123762810918185332530969408759740439734724440219778 (-967433999122701987/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p61_0 : ChartTree 45 8 :=
  .split 2 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p61_0_0)
          (.split 0 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p61_0_1)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p61_0_2)))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p61_0_3)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p61_0_4)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p61_0_5)
        (.split 2 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p61_0_6)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p61_0_7))))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p61_0_8)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p61_0_9))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p61_0_10))

private theorem support_Hlawka330_advB1Span2Cap64p61_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p61_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p61_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p61_0_0.Valid model_Hlawka330_advB1Span2Cap64p61_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p61_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p61_0_1.Valid model_Hlawka330_advB1Span2Cap64p61_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p61_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p61_0_2.Valid model_Hlawka330_advB1Span2Cap64p61_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p61_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p61_0_3.Valid model_Hlawka330_advB1Span2Cap64p61_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p61_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p61_0_4.Valid model_Hlawka330_advB1Span2Cap64p61_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p61_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p61_0_5.Valid model_Hlawka330_advB1Span2Cap64p61_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p61_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_0_6_valid : leaf_Hlawka330_advB1Span2Cap64p61_0_6.Valid model_Hlawka330_advB1Span2Cap64p61_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p61_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_0_7_valid : leaf_Hlawka330_advB1Span2Cap64p61_0_7.Valid model_Hlawka330_advB1Span2Cap64p61_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p61_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_0_8_valid : leaf_Hlawka330_advB1Span2Cap64p61_0_8.Valid model_Hlawka330_advB1Span2Cap64p61_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p61_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_0_9_valid : leaf_Hlawka330_advB1Span2Cap64p61_0_9.Valid model_Hlawka330_advB1Span2Cap64p61_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p61_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_0_10_valid : leaf_Hlawka330_advB1Span2Cap64p61_0_10.Valid model_Hlawka330_advB1Span2Cap64p61_0 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p61_0_10 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p61_0 : tree_Hlawka330_advB1Span2Cap64p61_0.Valid model_Hlawka330_advB1Span2Cap64p61_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p61_0_0_valid,⟨leaf_Hlawka330_advB1Span2Cap64p61_0_1_valid,leaf_Hlawka330_advB1Span2Cap64p61_0_2_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p61_0_3_valid,leaf_Hlawka330_advB1Span2Cap64p61_0_4_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p61_0_5_valid,⟨leaf_Hlawka330_advB1Span2Cap64p61_0_6_valid,leaf_Hlawka330_advB1Span2Cap64p61_0_7_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p61_0_8_valid,leaf_Hlawka330_advB1Span2Cap64p61_0_9_valid⟩,leaf_Hlawka330_advB1Span2Cap64p61_0_10_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p61_0.orders model_Hlawka330_advB1Span2Cap64p61_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p61_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p61_0.orders model_Hlawka330_advB1Span2Cap64p61_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p61_0.orders model_Hlawka330_advB1Span2Cap64p61_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p61_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_7_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p61_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p61_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p61_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p61_0.signs i (model_Hlawka330_advB1Span2Cap64p61_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p61_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p61_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p61_0 valid_Hlawka330_advB1Span2Cap64p61_0
private def cap_Hlawka330_advB1Span2Cap64p61_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p61_1_5_valid : cap_Hlawka330_advB1Span2Cap64p61_1_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p61_1_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p61_1 : ChartReplay 128 21 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2314798647849368892888223055806896289230715248834869778911501994444513306758533155121404945382852798056854947644214016216604634804649620491676023480683747276425745123788960419750626145903489666587744540389148835563168323187254217472670750020526907548799512053126020762024143863854660013783933481847609534147513156059651643985042828104313524780926673180791691892134557388032869323158804292569522733816215000422383777880139042823253828710957517234336107410961889382161599126428125964031005708353300744443057428214987560591622754165716203394294757 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p61_0_1,cap_Hlawka330_advB1Span2Cap64p61_0_3,cap_Hlawka330_advB1Span2Cap64p61_0_2,cap_Hlawka330_advB1Span2Cap64p61_0_4,cap_Hlawka330_advB1Span2Cap64p61_0_7,cap_Hlawka330_advB1Span2Cap64p61_1_5,cap_Hlawka330_advB1Span2Cap64p61_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p61_1_0 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 2242265742637082180040120728566588344672185483346491462937807304586247884076489341213601235268761573685931128069129212811801201583999034586579356277432131323127864173641928413702789131378382892639288936079974574963486848569957559329586200922226817 (-1061186555219907451269/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_1_1 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 1717976437815821412772459847587748895417397039033458385537577148474882686843100618775161210698816673057751362445157191511579330445764025917693138493146428601613886641952515167564899092082830264824697816450515522408365058556385917983936643471524097 (-42953760805067699301/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_1_2 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 2966450581365480636015179473453873083361608057208930181997029990309729806523988424155472357088251471831195502651632572891531082772415265614782408263588235376586476632892492992041074579150680856286925146989604408659636160171392648418924194124755073 (-131330562833848355499/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_1_3 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 3494577041976617580617217136915415746199085462336372990839988362465198296708119765391525306901771304238869148475618167503631404938378613929568152900836746538440728209415101531286407733912645497363526102032094196685935925567317748223885981551513729 (-503117396338022751033/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_1_4 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 2822410165247057331828676678510220913324603189172545859186852168948837194227012495498148717812108468347387615275977259870159783074251502751548218308652863952842256916036395463663082610356678352478923996553291975512415715810977850513328118550503553 (-536173591856004302643/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_1_5 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 2250319479866226191976469939805349645879544089315810777915038172269308404234612082872571696488233739645601935866915016121722341087791140336658259263454521899122124248673419983672983262330323873242563795557439964335671700171321332825183311147888897 (-1062369200302094749989/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_1_6 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 2331027589792852502277866326235457149869735901202181982607265859611818131205623714052798030445037701224614506704922335768488879968076801982440804089813714701964892953348318526101146472169301968986476420241115134123081489742022816918312616290390273 (-2152199107457211033951/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p61_1 : ChartTree 21 7 :=
  .split 1 false
    (.split 0 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p61_1_0)
      (.split 2 true
        (.split 2 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p61_1_1)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p61_1_2))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p61_1_3)))
    (.split 0 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p61_1_4)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p61_1_5)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p61_1_6)))

private theorem support_Hlawka330_advB1Span2Cap64p61_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p61_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p61_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p61_1_0.Valid model_Hlawka330_advB1Span2Cap64p61_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p61_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_1_1_valid : leaf_Hlawka330_advB1Span2Cap64p61_1_1.Valid model_Hlawka330_advB1Span2Cap64p61_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p61_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_1_2_valid : leaf_Hlawka330_advB1Span2Cap64p61_1_2.Valid model_Hlawka330_advB1Span2Cap64p61_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p61_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_1_3_valid : leaf_Hlawka330_advB1Span2Cap64p61_1_3.Valid model_Hlawka330_advB1Span2Cap64p61_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p61_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_1_4_valid : leaf_Hlawka330_advB1Span2Cap64p61_1_4.Valid model_Hlawka330_advB1Span2Cap64p61_1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p61_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_1_5_valid : leaf_Hlawka330_advB1Span2Cap64p61_1_5.Valid model_Hlawka330_advB1Span2Cap64p61_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p61_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_1_6_valid : leaf_Hlawka330_advB1Span2Cap64p61_1_6.Valid model_Hlawka330_advB1Span2Cap64p61_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p61_1_6 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p61_1 : tree_Hlawka330_advB1Span2Cap64p61_1.Valid model_Hlawka330_advB1Span2Cap64p61_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB1Span2Cap64p61_1_0_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p61_1_1_valid,leaf_Hlawka330_advB1Span2Cap64p61_1_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p61_1_3_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p61_1_4_valid,⟨leaf_Hlawka330_advB1Span2Cap64p61_1_5_valid,leaf_Hlawka330_advB1Span2Cap64p61_1_6_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p61_1.orders model_Hlawka330_advB1Span2Cap64p61_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p61_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p61_1.orders model_Hlawka330_advB1Span2Cap64p61_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p61_1.orders model_Hlawka330_advB1Span2Cap64p61_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p61_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_1_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p61_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p61_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p61_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p61_1.signs i (model_Hlawka330_advB1Span2Cap64p61_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p61_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p61_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p61_1 valid_Hlawka330_advB1Span2Cap64p61_1
private def cap_Hlawka330_advB1Span2Cap64p61_2_8 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3620062366633/5000000000000:ℚ),(13825311/50000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p61_2_8_valid : cap_Hlawka330_advB1Span2Cap64p61_2_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p61_2_8) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p61_2_9 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909255266633/5000000000000:ℚ),(24705397/50000000:ℚ),(17161367/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p61_2_9_valid : cap_Hlawka330_advB1Span2Cap64p61_2_9.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p61_2_9) (p:=(67/20:ℚ)) (caps:=![⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p61_2 : ChartReplay 128 84 10 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 128773430636513601616131423722921948555309957294516038031834674061034482406455684838620937391342803437648732038882273049434039171542857183157344960683236519893260150136514716599492482816559073371612375478026245131397158739832316826544297693932221217040740927636390883205717690339305022873089174070225503848119330805969289352306902354874393994610503924111630288831288512912458902133511051277335447143270129299319340981123970926845653638058091103372237010726581592713771408744995673642828448313814726459448705670355030541593341036993794065162130837295634316884995538179342173818154568148280313028315477597879996821521863977345099038569010928038502974723707519549337748698355038041906056082385693191362638858203256813049083829953078225124775059139426868483796616289499633109123163631577924460252109360136767479400944764812363019205426328067473449360884263780786230931674082983712119841417880315209068242892258010611637337984651253481904005328101539648857898151649475969482023338527603191282292905122278063099898240431406957789324631651998963076526521900055317623056957018010251902437542448932707907656067999222171140873432428774541653756361464338223552790232962311085715830428129612006822661571444261029233545395872347274543787611693864145271267398751681125528549113536417328674533423507991265569502388452403295881205028098274021022760434032955690298251157411914366797603218983910382163987888038964062059394186473914135650566138499719988664482510819303182832028762307085388501033503537307655953719728490094611460197138768685537679216260243296500868262514640407339873070611678829345559139883443492091620530988155326265414912147341855621429723530374041031750310827908817989938071025097284290116270543062125741993551085048529300044501798071580914841123711513379386508835677144456334270049427227153250715656591650850889883129035119111590666936286986659265397290840733278852773729157894479618924237776600609593444352210915115653951768025327143172855759398087552735509187130967317837407027212264888129420952983150213526631984352549598816387788276253356597642812160086490702494943630002892552366901431188334507391838581115488945293310892205598165455673256425153523619545172179604633661 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p61_0_0,cap_Hlawka330_advB1Span2Cap64p61_0_2,cap_Hlawka330_advB1Span2Cap64p61_0_5,cap_Hlawka330_advB1Span2Cap64p61_0_7,cap_Hlawka330_advB1Span2Cap64p61_0_1,cap_Hlawka330_advB1Span2Cap64p61_0_6,cap_Hlawka330_advB1Span2Cap64p61_0_4,cap_Hlawka330_advB1Span2Cap64p61_1_5,cap_Hlawka330_advB1Span2Cap64p61_2_8,cap_Hlawka330_advB1Span2Cap64p61_2_9]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p61_2_0 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 2324422374511525708984296880141003198504341820717231518732329764897095955424338001013944196882033729745034103803190841475874958704822445170113891344794284694650321292172156679960682664702833750778209322220379828400388931103003756260660655504032000 (-2140281150547010716443/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_1 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 2043745382519000947117947197677921407522464489769758315715395587883888150490427476109228083679006527147312070036485035698444309600371743268039846868930103811780817044721174656203137488601476564016196725747060605780045556267610988059322966082515200 (-2089232729573235070389/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_2 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 2477751517063470630293450607302585660932226355740977652353858779777886502248311473513707980516862031415815852495807515698638768417723957047554279029429763940584431280852190405146262888405085782933287896429773039524872850191428581279194511932981507 (-2151809037809712504777/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_3 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 2255269152189138630867957125672632982325871362091596047953880737998896111270526447333512166767870268615366814409061937484298539831394264850481287753393763503735275845290763077814257440670677299487941685705517262525783245938600965444319577457053829 (-658980110655147/156250000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_4 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 2555344361903372788168309013350892189787439956430840530476249338417982053909690903035565454122688813854194662525394219458333970765332070447771413548714818831302724599373371619326207356344433955565448818778492324688301760194851355761070658637299841 (-26744348736241208463/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_5 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 2543601988487071550595253536591279532819938943895388327937169760023817088820458290480421499446274798696375050388960477185987956133377231639024483623627550086618717483355073516600443543099118965126624090921167499121271351225846668447315437654900998 (-1067165162350975800339/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_6 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 1383170796787138114494204645448883308317304766772488658916481570042449491497861151917330558894870485946693504258015630643963692518761689596237213966068798488210446780502466240922169645129444396687789500602772235685544720742550746329867107193577733 (-428888853622902247623/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_7 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 1427098060961205056533423988857733273631170458718606186584864723881385222573245407407145048457010904860685237098078928629136412419418487977674566006004469056109724125612607028192010335417639258440441938115893443469315951827573672953036026260132357 (-107604836601035255001/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_8 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 2239479580528324514976198107193515870403983777628812645187404425720816862840202018514895507147419569273883574511730779337039343206001777507122568060553149426826415600207066614836492409447367726691020443894277873164372617916100114935417097869484165 (-2121563091811543705419/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_9 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 2724002931026400012902782605406212201407605984339213831383696155991379100265873253519121827647283492818357243970631493089246423815962620466388144563371912064048916812873165492041651183314518185015101194577181115375763045567669606618332639097503873 (-2062690256440990761027/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_10 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3010017329962339099688823358961693046310364907114997679715443256064762641990785230970746269697826748171029194701722454711910019618853774283619370096937025598273038058271669334025541439929145139625512962376181214251681640001416336413212792661885057 (-104470223146946896293/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_11 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 2243302827256845517640565224956939585691164616109477409236151462364891147736319982625714859854505835962556868969806662575032925002214666926717050757994752078601792897781171127275235247019667795309147337954018716354059187569583401249092382910578950 (-1070902606465702179453/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_12 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 2060600612283300768159740222883561930655852226095857495015029598943564006513855248392535486672896550853180803632219774895312520813590749682305791861904676558053734106007791070855295101988978079793999743494423564992896951395476282762197111224881413 (-107582452290211175487/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_13 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 2304840812439844464631333008085336623819955640450751336365576868542378604622933980917033933750068915347453323932019022634322404552290667363345674928352102009661671354516437621519515958762703670981761211081249305074174892047908198906407397682090114 (-10508998549160191467/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_14 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 2193166782097032498804952581899631890857438420777914105610099874055579729783981300325656725397707226704753478601794661847047728926494594517295990173983595716588918572538181058131012651206525563522064482778568568285562780942155381959669167181295745 (-41620968845330397/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_15 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 2423020272269872481771432659085164733051545694356275684429297484187492219969043837811614112907766348734410677886443940200797692381146751843363663248099819806576874304500458288514789279562754194336886130449565406612506798873139191443477761998778497 (-263359951804710111183/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_16 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 1017538820847526278098359850064105159772456641330863192249362346455129001656525742511107622615212568862781600916302050287885175691564050312418076880448362896174995130527104241323964634648864702768363003800680766317920929853533434350562593586901254 (-267040588918617959457/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_17 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 1626133759616609275423565724787835816820944312045735747088779194540114838727325439581504061878961098008841024938058904952932366073837942757246564238320401791032886677474962145395142852898933090761557246485801791758353975128464535487766396861382918 (-1066702260243414958227/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_18 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 637746508804821010414169977499147436408222668331995710733292527749746157336032803405061527014626263183302015190054785816394984211138333188785315654668022645393000626392026678071751113827479681625192981679888153299980388325435685606651277230669953 (-2657025744777511419/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_19 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 2159024672821627639993964832719368364649212842347798891938900625130994338645060127017853640705551478301030454679202583339558419175332542126543037067892466451535205215097698832530114101353879559750047923762336252317647978967457904127779693299048577 (-1060084717934631060309/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_2_20 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 952680789603306362080238269199367710635217629517670926419045156053688249002144361688790288310680942983683405132888163257542893412097775660603650540266094917349492396371440299688484511747604661749454803891442071296396849484691847330609066241937667 (-1069234109929578080817/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p61_2 : ChartTree 84 10 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_1))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_2))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_3)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_4)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_5)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_6)))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_7))))
    (.split 2 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_8)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_9)
          (.split 0 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_10)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_11)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_12)))))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_13)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_14)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_15)
              (.split 2 false
                (.split 1 false
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_16)
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_17))
                (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_18)))
            (.split 1 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_19)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p61_2_20))))))

private theorem support_Hlawka330_advB1Span2Cap64p61_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p61_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_0.Valid model_Hlawka330_advB1Span2Cap64p61_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p61_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_1_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_1.Valid model_Hlawka330_advB1Span2Cap64p61_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p61_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_2_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_2.Valid model_Hlawka330_advB1Span2Cap64p61_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p61_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_3_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_3.Valid model_Hlawka330_advB1Span2Cap64p61_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p61_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_4_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_4.Valid model_Hlawka330_advB1Span2Cap64p61_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p61_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_5_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_5.Valid model_Hlawka330_advB1Span2Cap64p61_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p61_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_6_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_6.Valid model_Hlawka330_advB1Span2Cap64p61_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p61_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_7_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_7.Valid model_Hlawka330_advB1Span2Cap64p61_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p61_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_8_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_8.Valid model_Hlawka330_advB1Span2Cap64p61_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p61_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_9_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_9.Valid model_Hlawka330_advB1Span2Cap64p61_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p61_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_10_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_10.Valid model_Hlawka330_advB1Span2Cap64p61_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p61_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_11_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_11.Valid model_Hlawka330_advB1Span2Cap64p61_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p61_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_12_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_12.Valid model_Hlawka330_advB1Span2Cap64p61_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p61_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_13_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_13.Valid model_Hlawka330_advB1Span2Cap64p61_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p61_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_14_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_14.Valid model_Hlawka330_advB1Span2Cap64p61_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p61_2_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_15_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_15.Valid model_Hlawka330_advB1Span2Cap64p61_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p61_2_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_16_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_16.Valid model_Hlawka330_advB1Span2Cap64p61_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p61_2_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_17_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_17.Valid model_Hlawka330_advB1Span2Cap64p61_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p61_2_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_18_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_18.Valid model_Hlawka330_advB1Span2Cap64p61_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p61_2_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_19_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_19.Valid model_Hlawka330_advB1Span2Cap64p61_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p61_2_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_2_20_valid : leaf_Hlawka330_advB1Span2Cap64p61_2_20.Valid model_Hlawka330_advB1Span2Cap64p61_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p61_2_20 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p61_2 : tree_Hlawka330_advB1Span2Cap64p61_2.Valid model_Hlawka330_advB1Span2Cap64p61_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p61_2_0_valid,leaf_Hlawka330_advB1Span2Cap64p61_2_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p61_2_2_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p61_2_3_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p61_2_4_valid,⟨leaf_Hlawka330_advB1Span2Cap64p61_2_5_valid,leaf_Hlawka330_advB1Span2Cap64p61_2_6_valid⟩⟩,leaf_Hlawka330_advB1Span2Cap64p61_2_7_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p61_2_8_valid,⟨leaf_Hlawka330_advB1Span2Cap64p61_2_9_valid,⟨leaf_Hlawka330_advB1Span2Cap64p61_2_10_valid,⟨leaf_Hlawka330_advB1Span2Cap64p61_2_11_valid,leaf_Hlawka330_advB1Span2Cap64p61_2_12_valid⟩⟩⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p61_2_13_valid,⟨leaf_Hlawka330_advB1Span2Cap64p61_2_14_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p61_2_15_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p61_2_16_valid,leaf_Hlawka330_advB1Span2Cap64p61_2_17_valid⟩,leaf_Hlawka330_advB1Span2Cap64p61_2_18_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p61_2_19_valid,leaf_Hlawka330_advB1Span2Cap64p61_2_20_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p61_2.orders model_Hlawka330_advB1Span2Cap64p61_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p61_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p61_2.orders model_Hlawka330_advB1Span2Cap64p61_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p61_2.orders model_Hlawka330_advB1Span2Cap64p61_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p61_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_1_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_2_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_2_9_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p61_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p61_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p61_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p61_2.signs i (model_Hlawka330_advB1Span2Cap64p61_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p61_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p61_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p61_2 valid_Hlawka330_advB1Span2Cap64p61_2

private def model_Hlawka330_advB1Span2Cap64p61_3 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2941925193304243458509894002661966333892917470843056 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p61_3_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 724764601102014909848558013096600892993489863420632924371493911650319029459558224343288081775570776235851447459015637312361321306586917625161779923483751598762170497012339023428110295415645852176409774057828194165937410642926305323 (-117482040017219859/31250000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p61_3 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p61_3_0

private theorem support_Hlawka330_advB1Span2Cap64p61_3 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p61_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p61_3_0_valid : leaf_Hlawka330_advB1Span2Cap64p61_3_0.Valid model_Hlawka330_advB1Span2Cap64p61_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p61_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p61_3 : tree_Hlawka330_advB1Span2Cap64p61_3.Valid model_Hlawka330_advB1Span2Cap64p61_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p61_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p61_3.orders model_Hlawka330_advB1Span2Cap64p61_3.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p61_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p61_3.orders model_Hlawka330_advB1Span2Cap64p61_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p61_3.orders model_Hlawka330_advB1Span2Cap64p61_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p61_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p61_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p61_3.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p61_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p61_3.signs i (model_Hlawka330_advB1Span2Cap64p61_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p61_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p61_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p61_3 valid_Hlawka330_advB1Span2Cap64p61_3

private def model_Hlawka330_advB1Span2Cap64p61_4 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2941925193304243458509894002661966333892917470843056 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p61_4_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 724764601102014891700339172440628371034980392228172626442258663793360366213613269989063217588053823335697962542573692581068328226078461598755006138982697015072589752636693972491823405770802880853686465685903165127037545714642747435 (-11748203815395429/3125000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p61_4 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p61_4_0

private theorem support_Hlawka330_advB1Span2Cap64p61_4 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p61_4.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p61_4_0_valid : leaf_Hlawka330_advB1Span2Cap64p61_4_0.Valid model_Hlawka330_advB1Span2Cap64p61_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p61_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p61_4 : tree_Hlawka330_advB1Span2Cap64p61_4.Valid model_Hlawka330_advB1Span2Cap64p61_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p61_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_4 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p61_4.orders model_Hlawka330_advB1Span2Cap64p61_4.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p61_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p61_4.orders model_Hlawka330_advB1Span2Cap64p61_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p61_4.orders model_Hlawka330_advB1Span2Cap64p61_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p61_4.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p61_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p61_4.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p61_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p61_4.signs i (model_Hlawka330_advB1Span2Cap64p61_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p61_4 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p61_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p61_4 valid_Hlawka330_advB1Span2Cap64p61_4

private def model_Hlawka330_advB1Span2Cap64p61_5 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2941925193304243458509894002661966333892917470843056 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p61_5_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 724764601102014882813393503715050040101451220298251639795764506892040170393553832556481699869896218467872498410645771154819393769587638394206790779523402611193384605565935905448446570672858326200719883348946251662623377266328993826 (-23496407602752189/6250000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p61_5 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p61_5_0

private theorem support_Hlawka330_advB1Span2Cap64p61_5 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p61_5.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p61_5_0_valid : leaf_Hlawka330_advB1Span2Cap64p61_5_0.Valid model_Hlawka330_advB1Span2Cap64p61_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p61_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p61_5 : tree_Hlawka330_advB1Span2Cap64p61_5.Valid model_Hlawka330_advB1Span2Cap64p61_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p61_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_5 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p61_5.orders model_Hlawka330_advB1Span2Cap64p61_5.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p61_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p61_5.orders model_Hlawka330_advB1Span2Cap64p61_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p61_5.orders model_Hlawka330_advB1Span2Cap64p61_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p61_5.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p61_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p61_5.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p61_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p61_5.signs i (model_Hlawka330_advB1Span2Cap64p61_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p61_5 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p61_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p61_5 valid_Hlawka330_advB1Span2Cap64p61_5

private def model_Hlawka330_advB1Span2Cap64p61_6 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2941925193304243458509894002661966333892917470843056 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p61_6_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 724764601102014910708274316634578886771580093278148383503231737340663560318769204083698054328402096933504832304652912182424222816655530368622705243528056607682759518432694627975412030473306971059651220949909452251137117200817057826 (-4699281499182633/1250000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p61_6 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p61_6_0

private theorem support_Hlawka330_advB1Span2Cap64p61_6 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p61_6.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p61_6_0_valid : leaf_Hlawka330_advB1Span2Cap64p61_6_0.Valid model_Hlawka330_advB1Span2Cap64p61_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p61_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p61_6 : tree_Hlawka330_advB1Span2Cap64p61_6.Valid model_Hlawka330_advB1Span2Cap64p61_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p61_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_6 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p61_6.orders model_Hlawka330_advB1Span2Cap64p61_6.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p61_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p61_6.orders model_Hlawka330_advB1Span2Cap64p61_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p61_6.orders model_Hlawka330_advB1Span2Cap64p61_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p61_6.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p61_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p61_6.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p61_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p61_6.signs i (model_Hlawka330_advB1Span2Cap64p61_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p61_6 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p61_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p61_6 valid_Hlawka330_advB1Span2Cap64p61_6
private def model_Hlawka330_advB1Span2Cap64p61_7 : ChartReplay 128 28 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 24080220029078431198245367638086247663675895723952418838639532374224421738286564709870209288488564812194209907681800531177392638895550553911061565344476691124010048027315878661301336751600012851195757327812534447064599958470898983042834506627221349579549354090591404049697257785122297271802183937946438017350589758691093553791709496789221174166618624089187409308975521812118007524674543749607193103839181282724060720754581085472127406504009994759226384787193310904199633253324842147586059967282901665313357415956127543119350270290600205813152784498663847502754637585009907466230522477902178560045135755139989154879630344253670700803397915499324198654311589942475283888600957048619514492179901922994747959423869215423789456492 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p61_0_1,cap_Hlawka330_advB1Span2Cap64p61_0_3,cap_Hlawka330_advB1Span2Cap64p61_0_4,cap_Hlawka330_advB1Span2Cap64p61_0_6,cap_Hlawka330_advB1Span2Cap64p61_0_0,cap_Hlawka330_advB1Span2Cap64p61_0_2,cap_Hlawka330_advB1Span2Cap64p61_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p61_7_0 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2795605398400164849467993734125241343034345104922107434287509783527775999962227045596998786190319954699578348867020079074315054591719928424257355948163229039226040881390627848469146540037301789976992066325971202700204279133062889002364296366321793 (-2116865238393668076549/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_7_1 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 3115745132387698532393985354755469045592689412657020738378040963527362964886819933286338536920280037864840292490319095037053926727806015078832407706993429204722885601238593282472949290147281960972909415579290109957790557601548966715285249920061569 (-537600150608571318387/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_7_2 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2761039271128850589759564708539960602886033475640833614170211573955101933566595926496233866670535001685173096161118709123085156049657995154466011434521586664316065615789365522488729340247141250183706755152278982654352210724642211309008620274937987 (-214824573822887888739/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_7_3 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 1788823049287914707480831157616580265388824967917509946261898264966625196703308446358383015377087515869071495588317960884239115275656660579325667434285767264241415645113889412337370933100663028189464216375345804696281614413361206269367320128753923 (-2142865499523421709577/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_7_4 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2927193505940635077408574722299974995194289070045915827364708782133165414983898592378625874915550046263793260146549443006888139766988416703894499505257337286697605026001371241962354144416399709372653789816281559823257696749470768150579425341440129 (-2111667103516165983759/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_7_5 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 1838780386451540895809503025673366141696200711200894882490268943918594821624537597064012604062249042030698468246219496095164167708321833536536687246912017566740759619474625430450964677852375230474460122769614060932144610145763607068702821648191747 (-2145989464371992349711/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_7_6 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2395808522120192918933330784885244367259866190341079556520428342509120795919448452878845004390187048729511813705500732662525825830558805591174976824892739286294891901716909994296435269959106258957301047316374256635711505849758019132990566172643466 (-267916016210936544609/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_7_7 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2369979160759559207968040294866392297815789121242187920012888357437255438349398361484063292672678690801605283949939304703738665333565447682560615930609770480775310472748901114801501664953476366717969352436274793401935669855475470225580733781213320 (-2144785718621682901137/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_7_8 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 2341838863553169765970650974745537166428026155868689428997511441871467583495696273620631061208701911315054993257129132710384904809872185000179285369325607997847964680377844312248783792313278177043187045168576536227921947510540589363773275389444867 (-2143440620494247402589/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p61_7 : ChartTree 28 7 :=
  .split 0 false
    (.split 1 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p61_7_0)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p61_7_1))
    (.split 2 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p61_7_2)
        (.split 2 true
          (.split 1 true
            (.leaf leaf_Hlawka330_advB1Span2Cap64p61_7_3)
            (.split 1 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p61_7_4)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p61_7_5)))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p61_7_6)))
      (.split 2 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p61_7_7)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p61_7_8)))

private theorem support_Hlawka330_advB1Span2Cap64p61_7 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p61_7.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p61_7_0_valid : leaf_Hlawka330_advB1Span2Cap64p61_7_0.Valid model_Hlawka330_advB1Span2Cap64p61_7 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_7) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p61_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_7_1_valid : leaf_Hlawka330_advB1Span2Cap64p61_7_1.Valid model_Hlawka330_advB1Span2Cap64p61_7 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_7) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p61_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_7_2_valid : leaf_Hlawka330_advB1Span2Cap64p61_7_2.Valid model_Hlawka330_advB1Span2Cap64p61_7 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p61_7_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_7_3_valid : leaf_Hlawka330_advB1Span2Cap64p61_7_3.Valid model_Hlawka330_advB1Span2Cap64p61_7 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p61_7_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_7_4_valid : leaf_Hlawka330_advB1Span2Cap64p61_7_4.Valid model_Hlawka330_advB1Span2Cap64p61_7 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p61_7_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_7_5_valid : leaf_Hlawka330_advB1Span2Cap64p61_7_5.Valid model_Hlawka330_advB1Span2Cap64p61_7 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p61_7_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_7_6_valid : leaf_Hlawka330_advB1Span2Cap64p61_7_6.Valid model_Hlawka330_advB1Span2Cap64p61_7 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p61_7_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_7_7_valid : leaf_Hlawka330_advB1Span2Cap64p61_7_7.Valid model_Hlawka330_advB1Span2Cap64p61_7 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p61_7_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_7_8_valid : leaf_Hlawka330_advB1Span2Cap64p61_7_8.Valid model_Hlawka330_advB1Span2Cap64p61_7 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p61_7_8 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p61_7 : tree_Hlawka330_advB1Span2Cap64p61_7.Valid model_Hlawka330_advB1Span2Cap64p61_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB1Span2Cap64p61_7_0_valid,leaf_Hlawka330_advB1Span2Cap64p61_7_1_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p61_7_2_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p61_7_3_valid,⟨leaf_Hlawka330_advB1Span2Cap64p61_7_4_valid,leaf_Hlawka330_advB1Span2Cap64p61_7_5_valid⟩⟩,leaf_Hlawka330_advB1Span2Cap64p61_7_6_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p61_7_7_valid,leaf_Hlawka330_advB1Span2Cap64p61_7_8_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_7 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p61_7.orders model_Hlawka330_advB1Span2Cap64p61_7.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p61_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p61_7.orders model_Hlawka330_advB1Span2Cap64p61_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p61_7.orders model_Hlawka330_advB1Span2Cap64p61_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p61_7.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p61_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p61_7.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p61_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p61_7.signs i (model_Hlawka330_advB1Span2Cap64p61_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p61_7 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p61_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p61_7 valid_Hlawka330_advB1Span2Cap64p61_7
private def model_Hlawka330_advB1Span2Cap64p61_8 : ChartReplay 128 24 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1113981437002757986893205169074448931334728367450484350149746347386209765097833982949272420742033356180732042306597834376934451858375982296894913588911347808314931589705761600914209118323134372960988713025857266824591847526244861341702038711550990816323107222070209652887228175951334474703967598842547885456538780034312353450489809879015218588622192843131212690308431955689321877629768188448031973871492518385319989324673637765401736589014824108156463955682674674090027650999269457756511065182912716445312584090657442128364838203285158397416898088307489690205440961316638763816163270038538054151659336495514424033216005725 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p61_0_1,cap_Hlawka330_advB1Span2Cap64p61_0_3,cap_Hlawka330_advB1Span2Cap64p61_0_4,cap_Hlawka330_advB1Span2Cap64p61_0_6,cap_Hlawka330_advB1Span2Cap64p61_1_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p61_8_0 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 2379666795947141296304579507136995946144901212762074857530500053530872532656525729455377093590789445438162706440084043066333306582044037007658793551945146686600205578784763398982612663770788748000257406968004745467481731807625938060493732426936449 (-1057765742026551319299/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_8_1 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 2713532012518405711524689991212869405209031113330566303625330021666050195753519014779999759983304703561792174795866255768266134391593890888315757359306773628746471449871900434124085239929724558774782733652293819246251543895129674833312641980596353 (-1066317441221512552863/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_8_2 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 2262723575574196898684167617912164294422556220711789896991729195073257451234529028635987465708025946853010725102509761046253553237909504507689969737220867233540317076447873986707079537399838715770891107354987696179804603270839417475051841517473921 (-2120944716011016713199/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_8_3 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 1863244914654874735995154989050953332409319290958434208119812763507621488963578877566090544247295360754237744284016600417638346301621106125443818291960912350268269349378452008784212423079784832220142681204904120440321164222195495760370071978762499 (-535422036889748952219/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_8_4 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 2714090823384198549649831660300137026526520071845521766131560318425205146969993152117964730393918052176271219177386170590637228232808570255798001514060380548456173193367470430324029024487295299398248386142514298400845695262050132801604145902731393 (-1060471464956673513147/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_8_5 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 1712667682496925285214207717292774324987091125130809290672906180790206366838175440078969785318131672854937830988872089854718148350845284153656634341217003177615464074430546460603738611649055292344405468338485789573292600652182674213968535814066435 (-1051805453142142695987/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p61_8_6 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 1758720819069305850330165210871433508586265797271925527370392332121119587337654503394604719573084340707527548939958392166588622457508562080432916140055026840685044120228266685210106778614797143621489847129502161620938599204729596649728973067358467 (-2136044627692918258047/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p61_8 : ChartTree 24 5 :=
  .split 0 false
    (.split 1 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p61_8_0)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p61_8_1))
    (.split 1 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p61_8_2)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p61_8_3))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p61_8_4)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p61_8_5)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p61_8_6))))

private theorem support_Hlawka330_advB1Span2Cap64p61_8 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p61_8.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p61_8_0_valid : leaf_Hlawka330_advB1Span2Cap64p61_8_0.Valid model_Hlawka330_advB1Span2Cap64p61_8 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_8) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p61_8_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_8_1_valid : leaf_Hlawka330_advB1Span2Cap64p61_8_1.Valid model_Hlawka330_advB1Span2Cap64p61_8 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_8) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p61_8_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_8_2_valid : leaf_Hlawka330_advB1Span2Cap64p61_8_2.Valid model_Hlawka330_advB1Span2Cap64p61_8 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p61_8_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_8_3_valid : leaf_Hlawka330_advB1Span2Cap64p61_8_3.Valid model_Hlawka330_advB1Span2Cap64p61_8 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p61_8_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_8_4_valid : leaf_Hlawka330_advB1Span2Cap64p61_8_4.Valid model_Hlawka330_advB1Span2Cap64p61_8 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p61_8_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_8_5_valid : leaf_Hlawka330_advB1Span2Cap64p61_8_5.Valid model_Hlawka330_advB1Span2Cap64p61_8 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p61_8_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p61_8_6_valid : leaf_Hlawka330_advB1Span2Cap64p61_8_6.Valid model_Hlawka330_advB1Span2Cap64p61_8 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p61_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p61_8_6 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p61_8 : tree_Hlawka330_advB1Span2Cap64p61_8.Valid model_Hlawka330_advB1Span2Cap64p61_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB1Span2Cap64p61_8_0_valid,leaf_Hlawka330_advB1Span2Cap64p61_8_1_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p61_8_2_valid,leaf_Hlawka330_advB1Span2Cap64p61_8_3_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p61_8_4_valid,⟨leaf_Hlawka330_advB1Span2Cap64p61_8_5_valid,leaf_Hlawka330_advB1Span2Cap64p61_8_6_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_8 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p61_8.orders model_Hlawka330_advB1Span2Cap64p61_8.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p61_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p61_8.orders model_Hlawka330_advB1Span2Cap64p61_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p61_8.orders model_Hlawka330_advB1Span2Cap64p61_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p61_8.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p61_1_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p61_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p61_8.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p61_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p61_8.signs i (model_Hlawka330_advB1Span2Cap64p61_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p61_8 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p61_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p61_8 valid_Hlawka330_advB1Span2Cap64p61_8
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 9) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 9 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 9 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![false,true,true]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p61_8 p ha hb X h

#print axioms solution
