-- Prove2me | solution 1 for Hlawka330.advB1Span2p69
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:33:02.007305+00:00
-- url     : https://prove2.me/submissions/95118cac-01cb-4b79-b21e-f495eecd0c18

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
private def cap_adv330B1Span2p69_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p69_0_0_valid : cap_adv330B1Span2p69_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p69_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p69_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_adv330B1Span2p69_0_1_valid : cap_adv330B1Span2p69_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p69_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p69_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p69_0_2_valid : cap_adv330B1Span2p69_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p69_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p69_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p69_0_3_valid : cap_adv330B1Span2p69_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p69_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p69_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p69_0_4_valid : cap_adv330B1Span2p69_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p69_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p69_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p69_0_5_valid : cap_adv330B1Span2p69_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p69_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p69_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p69_0_6_valid : cap_adv330B1Span2p69_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p69_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p69_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p69_0_7_valid : cap_adv330B1Span2p69_0_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p69_0_7) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span2p69_0 : ChartReplay 128 90 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 28776907746639234381644091274009234024797293354542717239475101164528165421190103107196447457792990973495713689169662299018708484341157010663424819778575846137946588919676053828911570477925555737063321062544497905608008943766678601183765671609946551064270091092892595770789016518934209263939569184898088282259796157482345967958681386872594297418485074557001528011829238097851970900155219777482876192070812274221391603000260977241363453602748333927964335473002747615086039968600213194714931096930174854352909458033568855061112510464955248583557735924917524696830574605799874125830356609551448357123227907806469489219712690998044506411608194190457258330085129648505497527281434449177708723411170788893700925656774843453903273048777394152932932772883329212921565279162709427233210662445712689212431252364292507460825539608940175962122692094415784850080686569728427266797676379882628419572115328017862054816531962810897424090181686347085943364162363079606002456064415354040441915840774662876439229416837113520590505828705695121384326822610803612537767076984833049290357342908157786624905586351658962585232452567454051221686114439570485530752753045369091674439690191944591281841409723792348849441512328543226954653624789508907739710432108667294827312328737736719952915201471538586312560974304161752751243563842583730883748681808261627816916760753036501161577503310346327731133258183652673432391422262841830946156670232616574994938445482096885981080294675652735702138183354371900024790587878427716197580786254782349594551234667793125164628074866581684013561585018515641187527812138111964229993837887400637147254172760582795036520428066828455323139679494080881293066752103584591666294122623738143064733801024900380275830499179468270618696920005905875450976806682034446550402946142184665777266376120752196761533650822438658419604307640269098652175838176284695080120563426672571943788372860672138461097792274116068294570645984622479629025541388014181923727819060266844390161497643088203935797625076863139649238418521353331235817386382152490340895975292322307408724491268804516798544259999599561858821696527840018233237675253484647602757744309964076608694752169136740659045654894661874269413068608939585441054109889248857377153839140265778648567673660367518929792210851546932720304167988317031447019672996774109681259641961413943222115548783 j.val
  caps := ![cap_adv330B1Span2p69_0_0,cap_adv330B1Span2p69_0_1,cap_adv330B1Span2p69_0_2,cap_adv330B1Span2p69_0_3,cap_adv330B1Span2p69_0_4,cap_adv330B1Span2p69_0_5,cap_adv330B1Span2p69_0_6,cap_adv330B1Span2p69_0_7]
  extra := asRow 0 0

private def leaf_adv330B1Span2p69_0_0 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 199866804860407393990093011374338343996918003043958877593350301472245182453221616113000300928537647029067101480515778140902116962466015912692661398998841057691887403863349236385032534486104509993966195380247186003454353013783494787390881006391552 (-1063854805687722793161/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_1 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2187912074160746193488294015082472974300705616898202125797754665167973961271845126530803441421751402465114912121475008940772986723525707307832134277663949631267211572160613373587514364138010168472749435530704790505794343216299724078383653498388737 (-1072690715423870694549/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_2 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 756432008417669470626118381555826541567802042280516629892300785584189202480062385442741227155523780972386575017907783509133256718808417448338446080183325970648402148245588954717198257739964615262218928675556565850407310928758024161445182203207936 (-1072866558107857271103/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_3 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1587372982422249074952892553851530735951549363620459202489919509495119536773188555794073120965305951926981788542884649077696374016405915010883611044291078414307800838705710528917531484021592812010266081351963647041621967121548360199705009588973698 (-2086956069872071378401/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_4 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1020769473840256412979006163444086354169019548115067308696922602208837321571400395548296991870375115050378436408728726107330442379548551284824593120553305747900031542158736807051250427010508601990292870963840511899546709820512977612133887963287808 (-2126840865653354750163/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_5 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3380500182214144799241583248829537489026822496464666154528523322109805932553764554998951491930615444244191619304524708700936881267784092888706144191253102081771526876735456520548330625338086885685059980042740190952476430390637682040069760445489280 (-243346821819915951/62500000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_6 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 506425199982459428467452541347275433428096019834873604966808765065555216354964996140248678137208808152852323149917844740547171996552322285212606716347148251993130501734253221196015412332961070664481054584121754124132515162469845249923139777462528 (-1055497937148114716739/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_7 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1230877149992143372015360501991125520850110593818293046657856958229191954127794838851607551354693320961801949127550941404298479242946386930462436409489052636131026631673748413935264176604618091000449566307253815331982380660141998090625786149347458 (-1039525445038031271/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_8 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 912984901525529455829651933246135602801309647741168884299992775756972691961978432672243307323093293858478627807682563603249327457071207722188060252459389687612509723920150818477420962816280920336869816544747129539660283643201267704648405791277314 (-16647437248777407/3906250000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_9 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1317939565110128242619782970372916353639938992074550791987185833517947235351354063674504100107343567244457407768932306582538934188892604677594244704176359468894729578594904924119645120960347043227476497612956575559979461696129018487486447998095490 (-2152020263241827704191/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_10 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1293676509921006378200913485609281893717702060152308319780111620432664789784713970768451507938096663509877840568157934562397493748497062840077259682824631767853702700980397859394905314366708647690933852279618081960636259850929837673086693874503936 (-2152184989288854393483/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_11 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 957418309670141872990088611148701368867897225966830710817237125990814718077659867320803086477223680778907476096673156839467717832452134859406125519189851635503220675444146761182267456475850714496072901906087824954510940792899910142650402550878338 (-535539713625270705387/125000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_12 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1443591264426276750018642487009565782931734449524953440646201776081210275695915414570498481120844193709986615591791367802367400327643819597040238692486879380302721281813504346418802037877340654386545078227260272102069005177609017074621414761672834 (-2126004568166179010031/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_13 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1078120805508142265683579866571399041294091056979044106416822747612229859493373561675727281999441703772146650766544549014983263819646571641762144894150295056695971555639606255322498301173612145438030810603021992436870362109414035481056723046981762 (-266674046178064912023/62500000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_14 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3218305654004372868604504122591746892394032181778794158657772751458372031478797724214398863605721843191142481847761532766415674472175885466343398971001026877418924773026298771178118422617911617339838890291588779584582667768538975987237717919203456 (-2038851634407607566987/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_15 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2676893122541858827634062507365717015120138320115809078228139294791825918506217357586601896399617733026469329865048083185249496294043573615123106688981034310154399626568868491343308942814146214546705747491910262561194545351883379233599287663906946 (-86031053652322000509/20000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_16 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3490979413767697085458087889845968798619663579603310678029314727386198932201240513526527614293371418268319567936970810424239164112830244684240184517478273162210138969527017630574802509920131000920993707880116864987402973172429162855355510423588994 (-536757387492385353/125000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_17 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3508155958477481384910945786831464075408443251647211742001241218123961614786446692580281284721180889094387546998313307920372931703162596315697547247576360649131432634895439729272663575875635790751616766988419680422339710146691153574582276353011842 (-521912975678242361121/125000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_18 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2344639872412811683778334067921873244711902444194832160441767670384059800590495356470943022300561358158818294999743492546421201360629736752064782477330257310877294496280037308550979705144332581194603218829408125125040297004743848432272990927659138 (-1063018755574799072217/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_19 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3272470898979116913980933775658817542677730766432430066543430559508815084535406152944588096695412455707628712284207126695492404978309203423163478621140138095009000581710450262787978281281879311869738260023813074013120179066621109176867933736697986 (-1076078070935238378009/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_0_20 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3517640375506449386612562798929425695833792531234810225417059243045416185043702230893796216544850369029131090000824809516480640448158812063714582439467233965607657229387802745742471350583164152625738392588817852948009364411809645339336964924248194 (-506437840764118527/125000000000000000:ℚ) true)

private def tree_adv330B1Span2p69_0 : ChartTree 90 8 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B1Span2p69_0_0)
          (.leaf leaf_adv330B1Span2p69_0_1))
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv330B1Span2p69_0_2)
            (.leaf leaf_adv330B1Span2p69_0_3))
          (.split 0 false
            (.leaf leaf_adv330B1Span2p69_0_4)
            (.leaf leaf_adv330B1Span2p69_0_5))))
      (.split 1 false
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv330B1Span2p69_0_6)
            (.leaf leaf_adv330B1Span2p69_0_7))
          (.leaf leaf_adv330B1Span2p69_0_8))
        (.split 0 false
          (.split 2 false
            (.leaf leaf_adv330B1Span2p69_0_9)
            (.split 2 true
              (.leaf leaf_adv330B1Span2p69_0_10)
              (.leaf leaf_adv330B1Span2p69_0_11)))
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B1Span2p69_0_12)
              (.leaf leaf_adv330B1Span2p69_0_13))
            (.leaf leaf_adv330B1Span2p69_0_14)))))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_adv330B1Span2p69_0_15)
          (.leaf leaf_adv330B1Span2p69_0_16))
        (.split 2 false
          (.split 1 true
            (.leaf leaf_adv330B1Span2p69_0_17)
            (.leaf leaf_adv330B1Span2p69_0_18))
          (.leaf leaf_adv330B1Span2p69_0_19)))
      (.leaf leaf_adv330B1Span2p69_0_20))

private theorem support_adv330B1Span2p69_0 : ∀ j, ((model_adv330B1Span2p69_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p69_0_0_valid : leaf_adv330B1Span2p69_0_0.Valid model_adv330B1Span2p69_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B1Span2p69_0_0 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_1_valid : leaf_adv330B1Span2p69_0_1.Valid model_adv330B1Span2p69_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B1Span2p69_0_1 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_2_valid : leaf_adv330B1Span2p69_0_2.Valid model_adv330B1Span2p69_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv330B1Span2p69_0_2 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_3_valid : leaf_adv330B1Span2p69_0_3.Valid model_adv330B1Span2p69_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_adv330B1Span2p69_0_3 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_4_valid : leaf_adv330B1Span2p69_0_4.Valid model_adv330B1Span2p69_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_adv330B1Span2p69_0_4 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_5_valid : leaf_adv330B1Span2p69_0_5.Valid model_adv330B1Span2p69_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true true).bisect 0 false true) leaf_adv330B1Span2p69_0_5 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_6_valid : leaf_adv330B1Span2p69_0_6.Valid model_adv330B1Span2p69_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_adv330B1Span2p69_0_6 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_7_valid : leaf_adv330B1Span2p69_0_7.Valid model_adv330B1Span2p69_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_adv330B1Span2p69_0_7 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_8_valid : leaf_adv330B1Span2p69_0_8.Valid model_adv330B1Span2p69_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 2 true true) leaf_adv330B1Span2p69_0_8 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_9_valid : leaf_adv330B1Span2p69_0_9.Valid model_adv330B1Span2p69_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_adv330B1Span2p69_0_9 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_10_valid : leaf_adv330B1Span2p69_0_10.Valid model_adv330B1Span2p69_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true false) leaf_adv330B1Span2p69_0_10 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_11_valid : leaf_adv330B1Span2p69_0_11.Valid model_adv330B1Span2p69_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true true) leaf_adv330B1Span2p69_0_11 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_12_valid : leaf_adv330B1Span2p69_0_12.Valid model_adv330B1Span2p69_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false) leaf_adv330B1Span2p69_0_12 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_13_valid : leaf_adv330B1Span2p69_0_13.Valid model_adv330B1Span2p69_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B1Span2p69_0_13 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_14_valid : leaf_adv330B1Span2p69_0_14.Valid model_adv330B1Span2p69_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_adv330B1Span2p69_0_14 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_15_valid : leaf_adv330B1Span2p69_0_15.Valid model_adv330B1Span2p69_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv330B1Span2p69_0_15 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_16_valid : leaf_adv330B1Span2p69_0_16.Valid model_adv330B1Span2p69_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B1Span2p69_0_16 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_17_valid : leaf_adv330B1Span2p69_0_17.Valid model_adv330B1Span2p69_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv330B1Span2p69_0_17 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_18_valid : leaf_adv330B1Span2p69_0_18.Valid model_adv330B1Span2p69_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 1 true true) leaf_adv330B1Span2p69_0_18 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_19_valid : leaf_adv330B1Span2p69_0_19.Valid model_adv330B1Span2p69_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_adv330B1Span2p69_0_19 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_0_20_valid : leaf_adv330B1Span2p69_0_20.Valid model_adv330B1Span2p69_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) leaf_adv330B1Span2p69_0_20 (by decide +kernel)

private theorem valid_adv330B1Span2p69_0 : tree_adv330B1Span2p69_0.Valid model_adv330B1Span2p69_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B1Span2p69_0_0_valid,leaf_adv330B1Span2p69_0_1_valid⟩,⟨⟨leaf_adv330B1Span2p69_0_2_valid,leaf_adv330B1Span2p69_0_3_valid⟩,⟨leaf_adv330B1Span2p69_0_4_valid,leaf_adv330B1Span2p69_0_5_valid⟩⟩⟩,⟨⟨⟨leaf_adv330B1Span2p69_0_6_valid,leaf_adv330B1Span2p69_0_7_valid⟩,leaf_adv330B1Span2p69_0_8_valid⟩,⟨⟨leaf_adv330B1Span2p69_0_9_valid,⟨leaf_adv330B1Span2p69_0_10_valid,leaf_adv330B1Span2p69_0_11_valid⟩⟩,⟨⟨leaf_adv330B1Span2p69_0_12_valid,leaf_adv330B1Span2p69_0_13_valid⟩,leaf_adv330B1Span2p69_0_14_valid⟩⟩⟩⟩,⟨⟨⟨leaf_adv330B1Span2p69_0_15_valid,leaf_adv330B1Span2p69_0_16_valid⟩,⟨⟨leaf_adv330B1Span2p69_0_17_valid,leaf_adv330B1Span2p69_0_18_valid⟩,leaf_adv330B1Span2p69_0_19_valid⟩⟩,leaf_adv330B1Span2p69_0_20_valid⟩⟩

theorem middlePrimal_replay_adv330B1Span2p69_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p69_0.orders model_adv330B1Span2p69_0.signs := by
    simpa only [model_adv330B1Span2p69_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p69_0.orders model_adv330B1Span2p69_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p69_0.orders model_adv330B1Span2p69_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p69_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span2p69_0_0_valid
    · exact cap_adv330B1Span2p69_0_1_valid
    · exact cap_adv330B1Span2p69_0_2_valid
    · exact cap_adv330B1Span2p69_0_3_valid
    · exact cap_adv330B1Span2p69_0_4_valid
    · exact cap_adv330B1Span2p69_0_5_valid
    · exact cap_adv330B1Span2p69_0_6_valid
    · exact cap_adv330B1Span2p69_0_7_valid
  have hExtra : model_adv330B1Span2p69_0.extra.eval (chartPoint p X)≤model_adv330B1Span2p69_0.extra.bound := by
    simp only [model_adv330B1Span2p69_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p69_0.signs i (model_adv330B1Span2p69_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p69_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p69_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p69_0 valid_adv330B1Span2p69_0
private def cap_adv330B1Span2p69_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p69_1_1_valid : cap_adv330B1Span2p69_1_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p69_1_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span2p69_1 : ChartReplay 128 22 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 252043593321399561279341147324580241047268552220499992205069133857678311743803746681856654117403885655124822172713272691336509040555574732761579024318655471925889234743528063217223873102635025613217347792640565396604052251201724480672669379513806238789116037955204170209135678195612061691569747063430486692880268137261339237124539413354124307942657829851327177624116920672856113684029756539354633377109005699100511540693008799963400361989578608146302935485177372224461036517167556905629324131705118040623515293647885907870764367584730602506335240728311844572156749621680 j.val
  caps := ![cap_adv330B1Span2p69_0_0,cap_adv330B1Span2p69_1_1,cap_adv330B1Span2p69_0_1,cap_adv330B1Span2p69_0_2,cap_adv330B1Span2p69_0_4,cap_adv330B1Span2p69_0_7,cap_adv330B1Span2p69_0_3,cap_adv330B1Span2p69_0_6]
  extra := asRow 0 0

private def leaf_adv330B1Span2p69_1_0 : ReplayLeaf 22 8 := (decodeReplayLeaf 16 3095254844974086727788874196075683625479959784910489303863596242307286167398905836425929892533040644780843383124269478837897859017357738950168180981690435542253055930987787843114403149209997561896711474141710421344923918241006473360609469815976192 (-2119387435439413756437/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_1_1 : ReplayLeaf 22 8 := (decodeReplayLeaf 16 3561243902370413574817679114326432007785961724860174454491686935923785611388173603305647475990869229256844902750892451701142892068215962876314397943225060264978315359424953973104165496659489978232474903951119965654801723619326453945357052827373697 (-512715483049764222123/125000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_1_2 : ReplayLeaf 22 8 := (decodeReplayLeaf 16 1918756238996325428391674791794571017919307791891654161506249201581329151901618190463245783507953951689168450096019603418978884637222175082958011160864575820306051261601069140391604316346498685187566442625991254715026287280608947547338261104480386 (-2094517907727219782367/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_1_3 : ReplayLeaf 22 8 := (decodeReplayLeaf 16 3251539558876473800100229085330531309474257213714261280133185115765962374508258767073712572707567462129520034697204695872299322500178898108983770526108931876974437652726090986193003635177341003178877521343918082628890675130076934857638357480050818 (-131980421813506662699/31250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_1_4 : ReplayLeaf 22 8 := (decodeReplayLeaf 16 2958074643595185363924425131980970789084713420668743739887298268015474024318932995203215190178947820984482009976360957957856249525880408542963203229927429919669812677030852733201246285544852303418580868631430519260640842704205143584047623283253378 (-210647708081685527529/50000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_1_5 : ReplayLeaf 22 8 := (decodeReplayLeaf 16 2021065980757687306307159870649747004312214200699508393957396492636135040939798214514881110610871371833150948777048029200631891024411014224709371738978818291786600227522342863592540208669937782459414450917252281040919576621180032943316454421250310 (-534054663080573217279/125000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_1_6 : ReplayLeaf 22 8 := (decodeReplayLeaf 16 2457012846112233764422059101770993593513933663636898575732048811188296391202993202364146566299931798520753569029662743051219765938166696725124764826931690718921390708879292817885076808667464802311794292705609409309023961565014707963402851120562306 (-526132975094746081509/125000000000000000000:ℚ) true)

private def tree_adv330B1Span2p69_1 : ChartTree 22 8 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B1Span2p69_1_0)
          (.leaf leaf_adv330B1Span2p69_1_1))
        (.leaf leaf_adv330B1Span2p69_1_2))
      (.split 0 false
        (.leaf leaf_adv330B1Span2p69_1_3)
        (.leaf leaf_adv330B1Span2p69_1_4)))
    (.split 1 false
      (.leaf leaf_adv330B1Span2p69_1_5)
      (.leaf leaf_adv330B1Span2p69_1_6))

private theorem support_adv330B1Span2p69_1 : ∀ j, ((model_adv330B1Span2p69_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p69_1_0_valid : leaf_adv330B1Span2p69_1_0.Valid model_adv330B1Span2p69_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B1Span2p69_1_0 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_1_1_valid : leaf_adv330B1Span2p69_1_1.Valid model_adv330B1Span2p69_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B1Span2p69_1_1 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_1_2_valid : leaf_adv330B1Span2p69_1_2.Valid model_adv330B1Span2p69_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B1Span2p69_1_2 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_1_3_valid : leaf_adv330B1Span2p69_1_3.Valid model_adv330B1Span2p69_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B1Span2p69_1_3 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_1_4_valid : leaf_adv330B1Span2p69_1_4.Valid model_adv330B1Span2p69_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B1Span2p69_1_4 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_1_5_valid : leaf_adv330B1Span2p69_1_5.Valid model_adv330B1Span2p69_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false) leaf_adv330B1Span2p69_1_5 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_1_6_valid : leaf_adv330B1Span2p69_1_6.Valid model_adv330B1Span2p69_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) leaf_adv330B1Span2p69_1_6 (by decide +kernel)

private theorem valid_adv330B1Span2p69_1 : tree_adv330B1Span2p69_1.Valid model_adv330B1Span2p69_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B1Span2p69_1_0_valid,leaf_adv330B1Span2p69_1_1_valid⟩,leaf_adv330B1Span2p69_1_2_valid⟩,⟨leaf_adv330B1Span2p69_1_3_valid,leaf_adv330B1Span2p69_1_4_valid⟩⟩,⟨leaf_adv330B1Span2p69_1_5_valid,leaf_adv330B1Span2p69_1_6_valid⟩⟩

theorem middlePrimal_replay_adv330B1Span2p69_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p69_1.orders model_adv330B1Span2p69_1.signs := by
    simpa only [model_adv330B1Span2p69_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p69_1.orders model_adv330B1Span2p69_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p69_1.orders model_adv330B1Span2p69_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p69_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span2p69_0_0_valid
    · exact cap_adv330B1Span2p69_1_1_valid
    · exact cap_adv330B1Span2p69_0_1_valid
    · exact cap_adv330B1Span2p69_0_2_valid
    · exact cap_adv330B1Span2p69_0_4_valid
    · exact cap_adv330B1Span2p69_0_7_valid
    · exact cap_adv330B1Span2p69_0_3_valid
    · exact cap_adv330B1Span2p69_0_6_valid
  have hExtra : model_adv330B1Span2p69_1.extra.eval (chartPoint p X)≤model_adv330B1Span2p69_1.extra.bound := by
    simp only [model_adv330B1Span2p69_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p69_1.signs i (model_adv330B1Span2p69_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p69_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p69_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p69_1 valid_adv330B1Span2p69_1
private def model_adv330B1Span2p69_2 : ChartReplay 128 17 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 41794033058220567388966474594396740922302847649987762560026328168372722313865965538236129863700648469147019009407025396920848859769080058914336567345705160596984155862685704276116107167051846225587133255823354789560121592609814936090151979053702947328334552500185464723503623565719525244781992699506439288306914460541561604478353494836883225564681672512212606467059628955019628846053780356581811405996385116753652882943621775767245774741676 j.val
  caps := ![cap_adv330B1Span2p69_0_0,cap_adv330B1Span2p69_0_1,cap_adv330B1Span2p69_1_1,cap_adv330B1Span2p69_0_4,cap_adv330B1Span2p69_0_7,cap_adv330B1Span2p69_0_3]
  extra := asRow 0 0

private def leaf_adv330B1Span2p69_2_0 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3095314778963188511244216344077254764310420185983653576893320212010961599879864122184947596765779034361790035354358252311876973446073641452524554628356713472632382623274903141148730714202713562448813455322036445897920157015268348321515996448743680 (-423877523371176949797/100000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_2_1 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3565988715578035150798656498807870637702615060458093937613585810749737571996519552901806370069678802871294043996335807324308342539202096778093633336871744669060197869631972341927635125692831711806482272303100819264973272007965701849249746852094081 (-41071887656756103/10000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_2_2 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3637043832735813102044880657765782774024850648836730648658411160423707635331742220121054291150856134157257047872848136001726090522542528277301815992990857775720737888779869311501314070076287561920195074098757191920827182065176113228542223249354882 (-2094513880451592814647/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_2_3 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3251486657558844201597673203323092065587806312579596049190875962376433128428727071852707097196078065696042178789588923504586840162727951076031465737306387672265605190361489001654185207920512579263756458311641639941731342754976079886465724791394434 (-527920437139426167783/125000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_2_4 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 2980519362504778604258204319753525627879900764747294302324535490764223620363953069927972320192622828195552844479142884969319669418650315522019890234702251379063632496697955063592487243293194659380737153595147632710256580447827639556172017917538434 (-2107529544048297725841/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p69_2_5 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 2630455298839949657967614800769743440122152510447242952628060344453268469592364067863658800257351091897864939983509885235701231717454561569699234897398331576414462932374283375021981339658470619269361514760668137249586905885259217979371567560208514 (-215056896440208830781/50000000000000000000:ℚ) true)

private def tree_adv330B1Span2p69_2 : ChartTree 17 6 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B1Span2p69_2_0)
          (.leaf leaf_adv330B1Span2p69_2_1))
        (.leaf leaf_adv330B1Span2p69_2_2))
      (.split 0 false
        (.leaf leaf_adv330B1Span2p69_2_3)
        (.leaf leaf_adv330B1Span2p69_2_4)))
    (.leaf leaf_adv330B1Span2p69_2_5)

private theorem support_adv330B1Span2p69_2 : ∀ j, ((model_adv330B1Span2p69_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p69_2_0_valid : leaf_adv330B1Span2p69_2_0.Valid model_adv330B1Span2p69_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B1Span2p69_2_0 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_2_1_valid : leaf_adv330B1Span2p69_2_1.Valid model_adv330B1Span2p69_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B1Span2p69_2_1 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_2_2_valid : leaf_adv330B1Span2p69_2_2.Valid model_adv330B1Span2p69_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B1Span2p69_2_2 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_2_3_valid : leaf_adv330B1Span2p69_2_3.Valid model_adv330B1Span2p69_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B1Span2p69_2_3 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_2_4_valid : leaf_adv330B1Span2p69_2_4.Valid model_adv330B1Span2p69_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B1Span2p69_2_4 (by decide +kernel)
private theorem leaf_adv330B1Span2p69_2_5_valid : leaf_adv330B1Span2p69_2_5.Valid model_adv330B1Span2p69_2 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p69_2) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B1Span2p69_2_5 (by decide +kernel)

private theorem valid_adv330B1Span2p69_2 : tree_adv330B1Span2p69_2.Valid model_adv330B1Span2p69_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B1Span2p69_2_0_valid,leaf_adv330B1Span2p69_2_1_valid⟩,leaf_adv330B1Span2p69_2_2_valid⟩,⟨leaf_adv330B1Span2p69_2_3_valid,leaf_adv330B1Span2p69_2_4_valid⟩⟩,leaf_adv330B1Span2p69_2_5_valid⟩

theorem middlePrimal_replay_adv330B1Span2p69_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p69_2.orders model_adv330B1Span2p69_2.signs := by
    simpa only [model_adv330B1Span2p69_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p69_2.orders model_adv330B1Span2p69_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p69_2.orders model_adv330B1Span2p69_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p69_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span2p69_0_0_valid
    · exact cap_adv330B1Span2p69_0_1_valid
    · exact cap_adv330B1Span2p69_1_1_valid
    · exact cap_adv330B1Span2p69_0_4_valid
    · exact cap_adv330B1Span2p69_0_7_valid
    · exact cap_adv330B1Span2p69_0_3_valid
  have hExtra : model_adv330B1Span2p69_2.extra.eval (chartPoint p X)≤model_adv330B1Span2p69_2.extra.bound := by
    simp only [model_adv330B1Span2p69_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p69_2.signs i (model_adv330B1Span2p69_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p69_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p69_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p69_2 valid_adv330B1Span2p69_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,false,true]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B1Span2p69_0 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p69_1 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p69_2 p ha hb X h

#print axioms solution
