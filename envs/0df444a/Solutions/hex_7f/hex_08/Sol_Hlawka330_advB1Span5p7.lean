-- Prove2me | solution 1 for Hlawka330.advB1Span5p7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:24:37.335255+00:00
-- url     : https://prove2.me/submissions/c43e1932-d9b6-4cf0-a51d-8be73205df38

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B1Span5N128 : Array (ℕ × ℕ) := #[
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

def supportGridAdverse375BLower330B1Span5N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B1Span5N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B1Span5N128 : supportGridAdverse375BLower330B1Span5N128.Valid (17/12:ℚ) (17/12:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (27/8 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (455975716821/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (78377701891/500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2455975716821/2000000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2455975716821/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(27/8:ℚ)) ⟨2455975716821, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (553897304877/400000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(553897304877/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(27/8:ℚ)) ⟨553897304877, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (27/8 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(13864681/11306250:ℚ),(54502873/25125000:ℚ),(720403/1000000:ℚ),(455975716821/2000000000000:ℚ),(78377701891/500000000000:ℚ)⟩
private def cap_adv330B1Span5p7_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p7_0_0_valid : cap_adv330B1Span5p7_0_0.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p7_0_0) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p7_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(691017/12500000:ℚ),(691017/12500000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p7_0_1_valid : cap_adv330B1Span5p7_0_1.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p7_0_1) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(24097044147/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p7_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4889235043549/5000000000000:ℚ),(4979367/50000000:ℚ),(21809/2000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p7_0_2_valid : cap_adv330B1Span5p7_0_2.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p7_0_2) (p:=(27/8:ℚ)) (caps:=![⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p7_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(691017/12500000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p7_0_3_valid : cap_adv330B1Span5p7_0_3.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p7_0_3) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p7_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9778470079123/10000000000000:ℚ),(5493873/100000000:ℚ),(4979367/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p7_0_4_valid : cap_adv330B1Span5p7_0_4.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p7_0_4) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(24097044147/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p7_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2068233749911/2500000000000:ℚ),(10017359/25000000:ℚ),(162373/3125000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p7_0_5_valid : cap_adv330B1Span5p7_0_5.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p7_0_5) (p:=(27/8:ℚ)) (caps:=![⟨(24097044147/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p7_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1654586996821/2000000000000:ℚ),(4351861/20000000:ℚ),(10017359/25000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p7_0_6_valid : cap_adv330B1Span5p7_0_6.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p7_0_6) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p7_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11399393/50000000:ℚ),(11399393/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p7_0_7_valid : cap_adv330B1Span5p7_0_7.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p7_0_7) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p7_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11399393/50000000:ℚ),(691017/12500000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p7_0_8_valid : cap_adv330B1Span5p7_0_8.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p7_0_8) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span5p7_0 : ChartReplay 128 67 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span5N128 (by decide) (17/12:ℚ) 1419600845472961780096069186231671352264687504715821927408881282125075902658123531989447785776437749725854683676273781442522773883411672657343795169884460831437428076433342012929345654599794697773903156927870894289937973074725416268222005631729384355005728044458994443316656105397265435751828711692515484791360100300792876017906118334780413729501188438162256407575493781697855917414381455942914766956905958245528983283532590663694748863392806103374593932329198489421083912432797130548086213670342857657486710079465955407399064002813543509088217894771240631168333157557458581715240089657897469532427501362652181315925475013602694542848120053464635837065531829653654345340342210621091105126516746753276542604322350556353644048091965082123467134075331097898464946459401518022651914557892233216013525180534961617159325350131264225839646943062711814267792279700664771992987114860105426494461416571205245733130964865876621211492699636991262068450244828344130249078626965379613229157016321539425992878352339273178663717418404204470239440052515522382378270495519343531254956141226418470207680937788253370235261981720870422415820575699689515177594702526761730239293836350998511884677281650764589502960918370341445826775426204919652412663940243074127338581977107777772690596200169027147110589653809382973994087366156754327851059998154085054808901970480357065434000225376921514808335450308074434047572868563387625816665519515189288857858610872804011374551848763432224627292214976692564836108444940630507236469219580274041688769498582274338937018994425839433602790388306989525186615869970108853957039379633630260866027417001209643461662439952197115522628749298488678100357475350873269674675739344218208551528029966860182771238884545990770349317132 j.val
  caps := ![cap_adv330B1Span5p7_0_0,cap_adv330B1Span5p7_0_1,cap_adv330B1Span5p7_0_2,cap_adv330B1Span5p7_0_3,cap_adv330B1Span5p7_0_4,cap_adv330B1Span5p7_0_5,cap_adv330B1Span5p7_0_6,cap_adv330B1Span5p7_0_7,cap_adv330B1Span5p7_0_8]
  extra := asRow 0 0

private def leaf_adv330B1Span5p7_0_0 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3782473357751579114248956389361275266993025805142718600745144213552350517707949993810255754357588878976805657129872486695542715048372225934908067458326799274067892398791656285611789442723988065230524248561453166273796288442097116017896683612733570 (-87566228076792759242411/20100000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p7_0_1 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3763524918440913496903313009526879988645322375737722828547923055831817687570674219653056668895352452830047353182072528505261816184292010288296060489611057940080264700558314184058599770902080551364033807404494779566924134560258836887123291420745856 (-8712756166994854623479/2010000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p7_0_2 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3777546189977377238498467334906384009956089273358787061559780438055238037307667245018087032437482413730483392913001996648841429281195596325081117761469020136693227421346908957162125442487871937823206655222782172977247979551857454145124210461188226 (-218630401938961895252363/50250000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p7_0_3 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3668034732159190785103411471276762747964174575607480767485642980914639771797041337097272471512203679710007801224917201390159856765295560834544948974660485578135429698996352681065444662247720123122837589554814457136863171427304100621463169665556610 (-424584575780108569386751/100500000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p7_0_4 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3749629922427772884294317956721115700980561567978977351676186666023830671248568153383402906592750777468605584341999670412760299522290282205669304203309850682887395223179367074770428777366772380154370634032147705567461663462353127543039907445493890 (-108507356076574234678381/25125000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p7_0_5 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3447620076885405305687896992718182798715156748054928970304028123331968320720493061396842538593305163566526067619510346774549786668799681593805654265819935259410036137782438449009440406985415118341268498975933675775749044504288090664512627642310786 (-199535501826499138990601/50250000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p7_0_6 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3093821873044301619609084767639436864594218169511883303296417368351622273247453453903225083557482731252320140703157462857762255160530201028896495193088784273745168230877022492411498493530939350101830038737171669703577674738895213350500803359969410 (-358117938044628552153307/100500000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p7_0_7 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3752016055764420080395908348244151736698005690530330523898863561929239554134330303261379256441070387167693047012911035396653972936084997813729377575100571598572095156109900224205906902414390641199546200063987396256134142300555907128759856089346178 (-10857640689075981501493/2512500000000000000000:ℚ) true)
private def leaf_adv330B1Span5p7_0_8 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3762913414632942444431087437697077566578908594835589480731779075555183800536157317672677954153768359511998673544368062858547652663273612346860635787213405641291894060740153087831728722112221992184872245110907669215886610641224732578359673638826241 (-217783512330886649388623/50250000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p7_0_9 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3655800775006983787685328728554016074335072611643441454476764715706335389307765795824274555666925735027693518313238410237893400511581516088722891546165669867624810266662845226962608446147555347085486759442047856517719647757634877299439690355110018 (-2186245909686053917/502500000000000000:ℚ) true)
private def leaf_adv330B1Span5p7_0_10 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3737377784517464230961159101791878511255828133360299502320667672677214029878207141329538547762345238320727256164648513559408670072893495368853465548371035860800997494129672758065825622688364912400559051608860055760382372062272712651285241576263810 (-432611209165990797885781/100500000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p7_0_11 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3768560597731238048534107239146967482131107773936390856144012333478552498632169267721959991681269440365998982352737699258810422095073779527208298014012954848070825334927578915831873056468737958704606140777710177370473358017417809211971689715806465 (-436220700023581761909097/100500000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p7_0_12 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3054544975904677717080516732607363942675136074610452578490235923152489870938195827459889186516326748183854761841057829488989861671673907683347649815026869203700565490184761486982858710166418779519304988625686398381727171767855620851783392381988994 (-1313521912706292194771267/301500000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p7_0_13 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3627129589245238061431324728671154843405154206778400142955284024795453298811365655007486951383447294432752535637961278128108636205635787312310278826736795102846324391273918316758305265055290692218451465893379692515331695978974487493006246179438722 (-41984969262297421244077/10050000000000000000000:ℚ) true)

private def tree_adv330B1Span5p7_0 : ChartTree 67 9 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.split 1 true
                (.split 0 true
                  (.split 1 false
                    (.split 0 false
                      (.leaf leaf_adv330B1Span5p7_0_0)
                      (.leaf leaf_adv330B1Span5p7_0_1))
                    (.leaf leaf_adv330B1Span5p7_0_2))
                  (.leaf leaf_adv330B1Span5p7_0_3))
                (.leaf leaf_adv330B1Span5p7_0_4))
              (.leaf leaf_adv330B1Span5p7_0_5))
            (.leaf leaf_adv330B1Span5p7_0_6))
          (.leaf leaf_adv330B1Span5p7_0_7))
        (.split 0 false
          (.leaf leaf_adv330B1Span5p7_0_8)
          (.leaf leaf_adv330B1Span5p7_0_9)))
      (.leaf leaf_adv330B1Span5p7_0_10))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv330B1Span5p7_0_11)
        (.leaf leaf_adv330B1Span5p7_0_12))
      (.leaf leaf_adv330B1Span5p7_0_13))

private theorem support_adv330B1Span5p7_0 : ∀ j, ((model_adv330B1Span5p7_0.support j).witness).Valid supportGridAdverse375BLower330B1Span5N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span5p7_0_0_valid : leaf_adv330B1Span5p7_0_0.Valid model_adv330B1Span5p7_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p7_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B1Span5p7_0_0 (by decide +kernel)
private theorem leaf_adv330B1Span5p7_0_1_valid : leaf_adv330B1Span5p7_0_1.Valid model_adv330B1Span5p7_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p7_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B1Span5p7_0_1 (by decide +kernel)
private theorem leaf_adv330B1Span5p7_0_2_valid : leaf_adv330B1Span5p7_0_2.Valid model_adv330B1Span5p7_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p7_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv330B1Span5p7_0_2 (by decide +kernel)
private theorem leaf_adv330B1Span5p7_0_3_valid : leaf_adv330B1Span5p7_0_3.Valid model_adv330B1Span5p7_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p7_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B1Span5p7_0_3 (by decide +kernel)
private theorem leaf_adv330B1Span5p7_0_4_valid : leaf_adv330B1Span5p7_0_4.Valid model_adv330B1Span5p7_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p7_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv330B1Span5p7_0_4 (by decide +kernel)
private theorem leaf_adv330B1Span5p7_0_5_valid : leaf_adv330B1Span5p7_0_5.Valid model_adv330B1Span5p7_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p7_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B1Span5p7_0_5 (by decide +kernel)
private theorem leaf_adv330B1Span5p7_0_6_valid : leaf_adv330B1Span5p7_0_6.Valid model_adv330B1Span5p7_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p7_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv330B1Span5p7_0_6 (by decide +kernel)
private theorem leaf_adv330B1Span5p7_0_7_valid : leaf_adv330B1Span5p7_0_7.Valid model_adv330B1Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B1Span5p7_0_7 (by decide +kernel)
private theorem leaf_adv330B1Span5p7_0_8_valid : leaf_adv330B1Span5p7_0_8.Valid model_adv330B1Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B1Span5p7_0_8 (by decide +kernel)
private theorem leaf_adv330B1Span5p7_0_9_valid : leaf_adv330B1Span5p7_0_9.Valid model_adv330B1Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B1Span5p7_0_9 (by decide +kernel)
private theorem leaf_adv330B1Span5p7_0_10_valid : leaf_adv330B1Span5p7_0_10.Valid model_adv330B1Span5p7_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p7_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv330B1Span5p7_0_10 (by decide +kernel)
private theorem leaf_adv330B1Span5p7_0_11_valid : leaf_adv330B1Span5p7_0_11.Valid model_adv330B1Span5p7_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p7_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B1Span5p7_0_11 (by decide +kernel)
private theorem leaf_adv330B1Span5p7_0_12_valid : leaf_adv330B1Span5p7_0_12.Valid model_adv330B1Span5p7_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p7_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_adv330B1Span5p7_0_12 (by decide +kernel)
private theorem leaf_adv330B1Span5p7_0_13_valid : leaf_adv330B1Span5p7_0_13.Valid model_adv330B1Span5p7_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p7_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv330B1Span5p7_0_13 (by decide +kernel)

private theorem valid_adv330B1Span5p7_0 : tree_adv330B1Span5p7_0.Valid model_adv330B1Span5p7_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B1Span5p7_0_0_valid,leaf_adv330B1Span5p7_0_1_valid⟩,leaf_adv330B1Span5p7_0_2_valid⟩,leaf_adv330B1Span5p7_0_3_valid⟩,leaf_adv330B1Span5p7_0_4_valid⟩,leaf_adv330B1Span5p7_0_5_valid⟩,leaf_adv330B1Span5p7_0_6_valid⟩,leaf_adv330B1Span5p7_0_7_valid⟩,⟨leaf_adv330B1Span5p7_0_8_valid,leaf_adv330B1Span5p7_0_9_valid⟩⟩,leaf_adv330B1Span5p7_0_10_valid⟩,⟨⟨leaf_adv330B1Span5p7_0_11_valid,leaf_adv330B1Span5p7_0_12_valid⟩,leaf_adv330B1Span5p7_0_13_valid⟩⟩

theorem middlePrimal_replay_adv330B1Span5p7_0 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span5p7_0.orders model_adv330B1Span5p7_0.signs := by
    simpa only [model_adv330B1Span5p7_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span5p7_0.orders model_adv330B1Span5p7_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span5p7_0.orders model_adv330B1Span5p7_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span5p7_0.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span5p7_0_0_valid
    · exact cap_adv330B1Span5p7_0_1_valid
    · exact cap_adv330B1Span5p7_0_2_valid
    · exact cap_adv330B1Span5p7_0_3_valid
    · exact cap_adv330B1Span5p7_0_4_valid
    · exact cap_adv330B1Span5p7_0_5_valid
    · exact cap_adv330B1Span5p7_0_6_valid
    · exact cap_adv330B1Span5p7_0_7_valid
    · exact cap_adv330B1Span5p7_0_8_valid
  have hExtra : model_adv330B1Span5p7_0.extra.eval (chartPoint p X)≤model_adv330B1Span5p7_0.extra.bound := by
    simp only [model_adv330B1Span5p7_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span5p7_0.signs i (model_adv330B1Span5p7_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span5p7_0 p (27/8 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span5N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span5N128,support_adv330B1Span5p7_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span5p7_0 valid_adv330B1Span5p7_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (27/8 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B1Span5p7_0 p ha hb X h

#print axioms solution
