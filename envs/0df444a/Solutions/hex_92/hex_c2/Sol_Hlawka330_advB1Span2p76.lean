-- Prove2me | solution 1 for Hlawka330.advB1Span2p76
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:08:55.562493+00:00
-- url     : https://prove2.me/submissions/dc5885c9-d0dc-46db-a315-d8468e09c183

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
private def cap_adv330B1Span2p76_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p76_0_0_valid : cap_adv330B1Span2p76_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p76_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p76_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_adv330B1Span2p76_0_1_valid : cap_adv330B1Span2p76_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p76_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p76_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p76_0_2_valid : cap_adv330B1Span2p76_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p76_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p76_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p76_0_3_valid : cap_adv330B1Span2p76_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p76_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p76_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p76_0_4_valid : cap_adv330B1Span2p76_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p76_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p76_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p76_0_5_valid : cap_adv330B1Span2p76_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p76_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p76_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p76_0_6_valid : cap_adv330B1Span2p76_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p76_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p76_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p76_0_7_valid : cap_adv330B1Span2p76_0_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p76_0_7) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span2p76_0 : ChartReplay 128 94 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 2113020663686300972982267487652290600269206074420649406475786271546662114926781959677251264089372567043033015306500294248468417403320094538660573932321346645683872066099465726981995426664795669444573610003193119300804610031450227458747063395031847913068640962196327370919925196944194721218519821974493860637666084357503976277345657738639865683694345666681969153668043137783560713886356272901196314665831534779362090170049726663883010163786888656736278791037856254573914862889859262017218943690123695760974254588278558157006294542891320694942649870222423904388094688020165519388150484181285514974667669605677002101552477693098766033926390950863786244331016321969412585103028547034625405357967584733868088105203848434198883500634413087670322516251847114994672280527544212525838169196497184098756292545053913041969277346333020699934001385866558238344005682257114672717070238701572043514242725689250010349191849202922140732089417177861868686353945392379438306485150647391462838060563447386696655271286665615817257052167048338640348481911232278158504844802296497397362222995380358459919871513803035126963931585979226259560461975606943658113290880100272196327898366955136411478371119349510994926996647417711066937714767371486275692560313838419388504478215702864339026708080843449921083850454398791117143040542639000106545097564632024751488254384951879339637225431273374103797372962234908848759333518869578317872746281319322832320221557548193637487360658864495379614319303630587068894329819379282336122709739010807954441092059337848930725044380646748251950976312848240743210950264068722976927691828659534623292540846798333127821426226937448912249577148621597742265782762948116539469626027037802153730606308059289301640531001700344427519549173409202361677640019727407365504944885477144763992324176268691921250294893231654865784739212452636078022217594686745252337271179731197999667759867116819274303937765274312996701159070404177372215024944093942878310914263507616330196650180770228290592063944641267634170642169919488054502446901215293487767618274374629593198656943323714914801635453659732030383378037778351885347994970021260586568920537157743387847594901456305419585691040031338278714991371849006523602265379830519942977723940246250427870177574008238621827623413746215701417784295710183454047548071829320954872083572779050213899112652416013084005776958288427508614471310948272320339358788952399609733846745401601421981743327952248363642934 j.val
  caps := ![cap_adv330B1Span2p76_0_0,cap_adv330B1Span2p76_0_1,cap_adv330B1Span2p76_0_2,cap_adv330B1Span2p76_0_3,cap_adv330B1Span2p76_0_4,cap_adv330B1Span2p76_0_5,cap_adv330B1Span2p76_0_6,cap_adv330B1Span2p76_0_7]
  extra := asRow 0 0

private def leaf_adv330B1Span2p76_0_0 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 166787853183077073210869780591986688337600048336740032693050897715503092187819593829855547533692940818896624510814029803790511145259631365030158486238311441205307663092997569192472180824975502133921143449981319917565747467378976664760183273832704 (-85342323669826377849/20000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_1 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 2089067277539862877393095865696056155721565079648277856507993466617221632558486670853244543283078474171701441848818229431495678755594944252356426879784888101750788017565658309898778719416062551696857141511406575507850328686176600686499899839611137 (-536709300851751064593/125000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_2 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 2757635953028012752011726629483133629614436200266267859002271857490895732450220366069841129892836591720945735886922222605765530125901376940504650797212660346666644482135010242911801796668966898532631408480311809766896280070000436376666264560513281 (-1066877383442790627/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_3 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1279990332156726012012591180552343191306497353226348721622904467680813890147593646216474475891482561738654926807998496534893987121508770613280017491640166729649308846266981052960153421484054436646927475900738655906811476313041854440793374366105857 (-1074427310385817828113/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_4 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1097256522255419191065212657761146931241390311997129398137045444419067844581877042486044589194371871037543326416676141005642313302991672312927533517167275596702153122254816359386440949781255041741256661063199685370204531720366779518755931418063105 (-536477146262159296221/125000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_5 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 484068233184680066910378943125707393227200015539389376018846990546116945948718362460954158693962417962254302826967505031406682918414159280428740149853501778022980847080477166473190891049564881342926230141070904375299318922560854705693652635836546 (-1073795047360999687287/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_6 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 965094783145200951063212371393274734614831638752742250331486360403424902036092880027411339658373388119739830303782027747266128067997857812574299524415455566871519700813589856844063791899366888538981402167626834953021232269308830356882794031349890 (-2131548644410239765987/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_7 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1456117832805589100260471265535958521739333213991735183619419834517532439574713022150873223571549735654218347068291605945142185077594918709873519220504545250092502930305070294548821770728500908159465549395993993758731188207027048997035978270187779 (-2148459638695747111869/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_8 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 828971774617086992020699047017484024035759868806395426636432601944914866207630931144613461692319657348998949703553382095934944188187843138298077765157799457178393834363400522072670544875166530217355203444759375548649066527485066971355558670295169 (-1030539308036987169909/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_9 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 990330482845856575006719223063575342201018277864467158631487542417966254966404736266817503995768469597410443402806366321457922287996401507315494361492886529140707827983938642143702363471033206852222197919130028449499978672649812437623473360007297 (-2128763282626618761363/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_10 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 2111275490312539988963862164300674272262094940764156171553519757946719011540256070944934742201703901195033278619299884553844291622369054753910856618549115228104500859134764537453731581881356000513573370915303057654707818163080491031367403129561347 (-66936232063274825709/15625000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_11 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1107136644265888069489772667510205144453788316576707443868757869039630959279493471052432537029724064447640192435548576776103641695310484862997110456151535783187290230801909062272060463772605057102815555988187941622982574260318964420239870736101635 (-2150795517187493430831/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_12 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 3319050079377616789878553603679811265160840172540435802688199347389606774163972347980593406193232484151108882139756614961293400761768396212617731268167923871608986067443916443862082855303397744541786199503810116109262878520726086773875692620832897 (-59730826805910393/15625000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_13 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 502104430817679352197387641408703667649822435063029401273922769084756938813743624334424639257810061003360117054308854492700744626454879397097175398928508318271849465315108115234301609002072524956425254887759767887293721192467867888863521863864450 (-1068180042468844824381/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_14 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1166342621635644002898080911289497831154168725555866161851760838116446693375296711742812596723723919172962416315073117708535263966777157882620710519346657098967749280536470694869957059593953207537321179786935126263221745224328724243787444785238146 (-2133121936073073980841/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_15 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 2100916729891061207953529872605698726679057372733257264129031896916457285669217069397320916476164581727259949567486996226020448457072130191311467844587338214257049793133655014860459792648702428280773619054863157003600444418526460979205864093827202 (-132606600763461031329/31250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_16 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 743195583017501356765278932112711119869938792248875955795754293839912901565928535904045407435083162482345710087139318317225937209166024719184775227585155194658780591783922373070839747371465365707645050329325535935005354993751690829199258927075458 (-2105134692315393080649/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_17 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 922308035955401463375158494532703877918761388249971028683400480372425398079878746942512640872713238257764683390204178577839429157082653446809826781276793788218317561216892326293504325542727767610086784974601045399488050037750107992185621729050754 (-33234336261424844553/7812500000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_18 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 521049640308853606035504695374017116549804278163132606132089988361994814349591561467832515141616662148402454071975211754078565846816540410026126231503567730568619874496627004118642471094860974725220322877815218022112735767944670588791645626736770 (-1076031045097412430159/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_19 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 2200169160988017079653908816732654961674886317459822390703398336955549418148507662193561635425644055019575310322053364345194349268069452059989900669074219784375667817729921557415533930463357694739994125852720681498357362521874889673468684831236226 (-103854663280881495261/25000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_20 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 901482915238919469342523857664957794421273387587311877673311083319392530266848776725857887838094578096741577167259812178434965416100438707072374755261341142913687449090927589427853896346590059677896687786732019236533527497675867200238712123666562 (-1066028871487821430971/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_21 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 919781092907722525464885730990003993958412534946765912042628565882898470812065648467235744518055192997964995525630248534324180700900302900335298752022774579026461572370668743719916328008520859964107232081507584177138761563102905237138508715004034 (-2146405339849245466971/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_0_22 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1041910986632192225493091499625912237612022374590370676346175208581984715043903150361663630954429178171918289983619295650457944612089893000734953336135003694673168615525697801978426366989897786936475675699665597697278749805510827985363539513639175 (-133523588311318439883/31250000000000000000:ℚ) true)

private def tree_adv330B1Span2p76_0 : ChartTree 94 8 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B1Span2p76_0_0)
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv330B1Span2p76_0_1)
              (.leaf leaf_adv330B1Span2p76_0_2))
            (.split 2 true
              (.leaf leaf_adv330B1Span2p76_0_3)
              (.leaf leaf_adv330B1Span2p76_0_4))))
        (.leaf leaf_adv330B1Span2p76_0_5))
      (.split 2 false
        (.split 0 false
          (.leaf leaf_adv330B1Span2p76_0_6)
          (.split 1 true
            (.leaf leaf_adv330B1Span2p76_0_7)
            (.leaf leaf_adv330B1Span2p76_0_8)))
        (.split 0 false
          (.leaf leaf_adv330B1Span2p76_0_9)
          (.split 2 true
            (.leaf leaf_adv330B1Span2p76_0_10)
            (.split 1 true
              (.leaf leaf_adv330B1Span2p76_0_11)
              (.leaf leaf_adv330B1Span2p76_0_12))))))
    (.split 0 true
      (.split 1 true
        (.split 2 false
          (.split 0 false
            (.leaf leaf_adv330B1Span2p76_0_13)
            (.split 2 true
              (.leaf leaf_adv330B1Span2p76_0_14)
              (.leaf leaf_adv330B1Span2p76_0_15)))
          (.split 2 true
            (.split 0 false
              (.leaf leaf_adv330B1Span2p76_0_16)
              (.leaf leaf_adv330B1Span2p76_0_17))
            (.leaf leaf_adv330B1Span2p76_0_18)))
        (.split 0 false
          (.leaf leaf_adv330B1Span2p76_0_19)
          (.leaf leaf_adv330B1Span2p76_0_20)))
      (.split 2 false
        (.leaf leaf_adv330B1Span2p76_0_21)
        (.leaf leaf_adv330B1Span2p76_0_22)))

private theorem support_adv330B1Span2p76_0 : ∀ j, ((model_adv330B1Span2p76_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p76_0_0_valid : leaf_adv330B1Span2p76_0_0.Valid model_adv330B1Span2p76_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv330B1Span2p76_0_0 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_1_valid : leaf_adv330B1Span2p76_0_1.Valid model_adv330B1Span2p76_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true false) leaf_adv330B1Span2p76_0_1 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_2_valid : leaf_adv330B1Span2p76_0_2.Valid model_adv330B1Span2p76_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_adv330B1Span2p76_0_2 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_3_valid : leaf_adv330B1Span2p76_0_3.Valid model_adv330B1Span2p76_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_adv330B1Span2p76_0_3 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_4_valid : leaf_adv330B1Span2p76_0_4.Valid model_adv330B1Span2p76_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_adv330B1Span2p76_0_4 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_5_valid : leaf_adv330B1Span2p76_0_5.Valid model_adv330B1Span2p76_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv330B1Span2p76_0_5 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_6_valid : leaf_adv330B1Span2p76_0_6.Valid model_adv330B1Span2p76_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 0 false false) leaf_adv330B1Span2p76_0_6 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_7_valid : leaf_adv330B1Span2p76_0_7.Valid model_adv330B1Span2p76_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_adv330B1Span2p76_0_7 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_8_valid : leaf_adv330B1Span2p76_0_8.Valid model_adv330B1Span2p76_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_adv330B1Span2p76_0_8 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_9_valid : leaf_adv330B1Span2p76_0_9.Valid model_adv330B1Span2p76_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false) leaf_adv330B1Span2p76_0_9 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_10_valid : leaf_adv330B1Span2p76_0_10.Valid model_adv330B1Span2p76_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_adv330B1Span2p76_0_10 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_11_valid : leaf_adv330B1Span2p76_0_11.Valid model_adv330B1Span2p76_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false) leaf_adv330B1Span2p76_0_11 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_12_valid : leaf_adv330B1Span2p76_0_12.Valid model_adv330B1Span2p76_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true true) leaf_adv330B1Span2p76_0_12 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_13_valid : leaf_adv330B1Span2p76_0_13.Valid model_adv330B1Span2p76_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false) leaf_adv330B1Span2p76_0_13 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_14_valid : leaf_adv330B1Span2p76_0_14.Valid model_adv330B1Span2p76_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false) leaf_adv330B1Span2p76_0_14 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_15_valid : leaf_adv330B1Span2p76_0_15.Valid model_adv330B1Span2p76_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_adv330B1Span2p76_0_15 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_16_valid : leaf_adv330B1Span2p76_0_16.Valid model_adv330B1Span2p76_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 0 false false) leaf_adv330B1Span2p76_0_16 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_17_valid : leaf_adv330B1Span2p76_0_17.Valid model_adv330B1Span2p76_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 0 false true) leaf_adv330B1Span2p76_0_17 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_18_valid : leaf_adv330B1Span2p76_0_18.Valid model_adv330B1Span2p76_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 2 true true) leaf_adv330B1Span2p76_0_18 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_19_valid : leaf_adv330B1Span2p76_0_19.Valid model_adv330B1Span2p76_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_adv330B1Span2p76_0_19 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_20_valid : leaf_adv330B1Span2p76_0_20.Valid model_adv330B1Span2p76_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_adv330B1Span2p76_0_20 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_21_valid : leaf_adv330B1Span2p76_0_21.Valid model_adv330B1Span2p76_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_adv330B1Span2p76_0_21 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_0_22_valid : leaf_adv330B1Span2p76_0_22.Valid model_adv330B1Span2p76_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_adv330B1Span2p76_0_22 (by decide +kernel)

private theorem valid_adv330B1Span2p76_0 : tree_adv330B1Span2p76_0.Valid model_adv330B1Span2p76_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B1Span2p76_0_0_valid,⟨⟨leaf_adv330B1Span2p76_0_1_valid,leaf_adv330B1Span2p76_0_2_valid⟩,⟨leaf_adv330B1Span2p76_0_3_valid,leaf_adv330B1Span2p76_0_4_valid⟩⟩⟩,leaf_adv330B1Span2p76_0_5_valid⟩,⟨⟨leaf_adv330B1Span2p76_0_6_valid,⟨leaf_adv330B1Span2p76_0_7_valid,leaf_adv330B1Span2p76_0_8_valid⟩⟩,⟨leaf_adv330B1Span2p76_0_9_valid,⟨leaf_adv330B1Span2p76_0_10_valid,⟨leaf_adv330B1Span2p76_0_11_valid,leaf_adv330B1Span2p76_0_12_valid⟩⟩⟩⟩⟩,⟨⟨⟨⟨leaf_adv330B1Span2p76_0_13_valid,⟨leaf_adv330B1Span2p76_0_14_valid,leaf_adv330B1Span2p76_0_15_valid⟩⟩,⟨⟨leaf_adv330B1Span2p76_0_16_valid,leaf_adv330B1Span2p76_0_17_valid⟩,leaf_adv330B1Span2p76_0_18_valid⟩⟩,⟨leaf_adv330B1Span2p76_0_19_valid,leaf_adv330B1Span2p76_0_20_valid⟩⟩,⟨leaf_adv330B1Span2p76_0_21_valid,leaf_adv330B1Span2p76_0_22_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B1Span2p76_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p76_0.orders model_adv330B1Span2p76_0.signs := by
    simpa only [model_adv330B1Span2p76_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p76_0.orders model_adv330B1Span2p76_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p76_0.orders model_adv330B1Span2p76_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p76_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span2p76_0_0_valid
    · exact cap_adv330B1Span2p76_0_1_valid
    · exact cap_adv330B1Span2p76_0_2_valid
    · exact cap_adv330B1Span2p76_0_3_valid
    · exact cap_adv330B1Span2p76_0_4_valid
    · exact cap_adv330B1Span2p76_0_5_valid
    · exact cap_adv330B1Span2p76_0_6_valid
    · exact cap_adv330B1Span2p76_0_7_valid
  have hExtra : model_adv330B1Span2p76_0.extra.eval (chartPoint p X)≤model_adv330B1Span2p76_0.extra.bound := by
    simp only [model_adv330B1Span2p76_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p76_0.signs i (model_adv330B1Span2p76_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p76_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p76_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p76_0 valid_adv330B1Span2p76_0
private def cap_adv330B1Span2p76_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p76_1_1_valid : cap_adv330B1Span2p76_1_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p76_1_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span2p76_1 : ChartReplay 128 30 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 202029483792908914288248029090061232574491889127322125199466681813166737939432335796598764640152087863296631797118838701198164847718432633057186754947658628877044585398392107723896278370117676781514802505809097867674613426023508532860433805306878858047745776612717916545913133844043786472633295816207178767693486432801436387708762508606285290448667762249212786488072617700345573710311793978831647009697547465867855396025936998227502620829120162729468447304398690895624471965406775780142058985802885057252214352781068787070093233319235732050211357344240166035709574470150172241855449733244152669032003048416113486109145869804937651066827777344927245799939543636364428632422492061708592286394567341580179112332261416094662391785240251655509403660155555880046952678892151222802435 j.val
  caps := ![cap_adv330B1Span2p76_0_0,cap_adv330B1Span2p76_1_1,cap_adv330B1Span2p76_0_1,cap_adv330B1Span2p76_0_6,cap_adv330B1Span2p76_0_2,cap_adv330B1Span2p76_0_3,cap_adv330B1Span2p76_0_7]
  extra := asRow 0 0

private def leaf_adv330B1Span2p76_1_0 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 244114576525085999126529997617169246581996792103360810573513489622395320029543700403433629655261182380814517669567691339221362433874799794400531615377352438159111533928145668706146784571919227605428721484914918573752235728140547983909869919473920 (-2127610255370393061501/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_1_1 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 1648738068074757838348398518698378706328332353279727744680167923355355633946236958932967940440999869269123478495152601385664025520015687688143291232376479311262416964673921220945044518194722666461189349964401994440595832361813919452127326809833602 (-1053429319264712443041/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_1_2 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 471672394353956490784438437589779272860877596508804811841020188583120877616788014043467460007152878917896055544560666383036856776686304574436525040757115313555220711891787334622207402466179426500690834998926119871956752799962221729538716351611010 (-42621882133562613/10000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_1_3 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 667713659637300980848552662333969272743796343234222635080781707164294616658410621920327859813420723887160629194303500346568191572853728252105923623285945000007019076791373258372448387462576035091157836984407464160987875812646633321035066798825602 (-215220770151243122829/50000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_1_4 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 776752183322449309347546517774468082367748758932751375736215701147334052375796483884076334608078572683872168775158595011354768855875865275513306842997206451564496897791501429143316860298577523193394716378098871813623881932852202821780223424430210 (-1074648711710663353683/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p76_1_5 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 1450934102757309079911111833250794318663355335701110518024230637026338656928160726251378541118729622784843591691178496793447819760761423255413850887833390769275800641353684399168830525467471055263525458870882622899182744554772978243584968460259458 (-2151603657997207707423/500000000000000000000:ℚ) true)

private def tree_adv330B1Span2p76_1 : ChartTree 30 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B1Span2p76_1_0)
          (.leaf leaf_adv330B1Span2p76_1_1))
        (.leaf leaf_adv330B1Span2p76_1_2))
      (.split 1 true
        (.leaf leaf_adv330B1Span2p76_1_3)
        (.leaf leaf_adv330B1Span2p76_1_4)))
    (.leaf leaf_adv330B1Span2p76_1_5)

private theorem support_adv330B1Span2p76_1 : ∀ j, ((model_adv330B1Span2p76_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p76_1_0_valid : leaf_adv330B1Span2p76_1_0.Valid model_adv330B1Span2p76_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B1Span2p76_1_0 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_1_1_valid : leaf_adv330B1Span2p76_1_1.Valid model_adv330B1Span2p76_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B1Span2p76_1_1 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_1_2_valid : leaf_adv330B1Span2p76_1_2.Valid model_adv330B1Span2p76_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B1Span2p76_1_2 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_1_3_valid : leaf_adv330B1Span2p76_1_3.Valid model_adv330B1Span2p76_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_adv330B1Span2p76_1_3 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_1_4_valid : leaf_adv330B1Span2p76_1_4.Valid model_adv330B1Span2p76_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true) leaf_adv330B1Span2p76_1_4 (by decide +kernel)
private theorem leaf_adv330B1Span2p76_1_5_valid : leaf_adv330B1Span2p76_1_5.Valid model_adv330B1Span2p76_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p76_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B1Span2p76_1_5 (by decide +kernel)

private theorem valid_adv330B1Span2p76_1 : tree_adv330B1Span2p76_1.Valid model_adv330B1Span2p76_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B1Span2p76_1_0_valid,leaf_adv330B1Span2p76_1_1_valid⟩,leaf_adv330B1Span2p76_1_2_valid⟩,⟨leaf_adv330B1Span2p76_1_3_valid,leaf_adv330B1Span2p76_1_4_valid⟩⟩,leaf_adv330B1Span2p76_1_5_valid⟩

theorem middlePrimal_replay_adv330B1Span2p76_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p76_1.orders model_adv330B1Span2p76_1.signs := by
    simpa only [model_adv330B1Span2p76_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p76_1.orders model_adv330B1Span2p76_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p76_1.orders model_adv330B1Span2p76_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p76_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span2p76_0_0_valid
    · exact cap_adv330B1Span2p76_1_1_valid
    · exact cap_adv330B1Span2p76_0_1_valid
    · exact cap_adv330B1Span2p76_0_6_valid
    · exact cap_adv330B1Span2p76_0_2_valid
    · exact cap_adv330B1Span2p76_0_3_valid
    · exact cap_adv330B1Span2p76_0_7_valid
  have hExtra : model_adv330B1Span2p76_1.extra.eval (chartPoint p X)≤model_adv330B1Span2p76_1.extra.bound := by
    simp only [model_adv330B1Span2p76_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p76_1.signs i (model_adv330B1Span2p76_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p76_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p76_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p76_1 valid_adv330B1Span2p76_1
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B1Span2p76_0 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p76_1 p ha hb X h

#print axioms solution
