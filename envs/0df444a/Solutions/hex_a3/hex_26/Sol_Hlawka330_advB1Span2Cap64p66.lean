-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p66
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:26:01.916042+00:00
-- url     : https://prove2.me/submissions/65be2ce6-54d1-42fa-986c-6698eab73e0c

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
private def cap_Hlawka330_advB1Span2Cap64p66_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p66_0_0_valid : cap_Hlawka330_advB1Span2Cap64p66_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p66_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p66_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(354013/6250000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p66_0_1_valid : cap_Hlawka330_advB1Span2Cap64p66_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p66_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p66_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(1125603/20000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p66_0_2_valid : cap_Hlawka330_advB1Span2Cap64p66_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p66_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p66_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p66_0_3_valid : cap_Hlawka330_advB1Span2Cap64p66_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p66_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p66_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p66_0_4_valid : cap_Hlawka330_advB1Span2Cap64p66_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p66_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p66_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p66_0_5_valid : cap_Hlawka330_advB1Span2Cap64p66_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p66_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p66_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p66_0_6_valid : cap_Hlawka330_advB1Span2Cap64p66_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p66_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p66_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p66_0_7_valid : cap_Hlawka330_advB1Span2Cap64p66_0_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p66_0_7) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p66_0 : ChartReplay 128 36 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 54024504918564544695416308848086210346563862937037391408529667307064021840955767101493388556800678462029592456249286106602054711033077547023755703791603386039943627584920594621954685173174393819169106506912596825729038264925148679832603833306615955541468625835794811648957327066947302797324134316343781297510015003710692808425102728915043369060363898362599965275491722758348757293265544169922195242569580193313813838114321608115345372101606935693103727472459519421094529861134924177947811913234572780941347305257793613144263533176808702783510822092328696070697102322653077682110221099821863953243179350578572175117352265636814873143823914885235649747912200845249798551552544391849191516410659442927528001082718611141418699581521761075847221484159598745498955813937837888703495406303168655675528605968591238502447083448803076383600527378658982309922069528127566549840590420318962256719404886199690932671861523783505583569593121896336 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p66_0_0,cap_Hlawka330_advB1Span2Cap64p66_0_1,cap_Hlawka330_advB1Span2Cap64p66_0_2,cap_Hlawka330_advB1Span2Cap64p66_0_3,cap_Hlawka330_advB1Span2Cap64p66_0_4,cap_Hlawka330_advB1Span2Cap64p66_0_5,cap_Hlawka330_advB1Span2Cap64p66_0_6,cap_Hlawka330_advB1Span2Cap64p66_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p66_0_0 : ReplayLeaf 36 8 := (decodeReplayLeaf 16 3737287453759443168367569249482691005616422235009430794521149270221161753638042375631773863635150517407363686371042116014291596779714885302516885546294246046709338997246575570173691625581103509356222190584974445213283913108208585914871291367129344 (-26903031517670728491/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_0_1 : ReplayLeaf 36 8 := (decodeReplayLeaf 16 3667489387556920128766639925092172729102727521578317982750070870944318478336873328168756122033955782693966353240707723262104401797030833724099849347169795210001516056798638773669437271251892031029006501637785500940774116368183486795242264231223424 (-1056023482299037071/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_0_2 : ReplayLeaf 36 8 := (decodeReplayLeaf 16 3302128065281262394761092699665836089126138129036144161741151731847397866126715961718631187415482410204086307116458856992486507662278488573088686892467041881668233253699283875909217527121264333286046526538491039250527158858813581946823971273441536 (-950820678955895559/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_0_3 : ReplayLeaf 36 8 := (decodeReplayLeaf 16 3074994447776820308850372824361190214044360111763452461833975234910819846949592890880222783223707961428838700356877597015783781346514584468165063775759487498614849857929369843346748820198724067018757792502938339758939997189592864144373453890781440 (-17708388241564917/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_0_4 : ReplayLeaf 36 8 := (decodeReplayLeaf 16 3411785333821304512766512960611067277345887004695519322982739515044802798718783007801322913414581911044104574332030880830905696230045894714544913940970522286822666717563564359391665452558991781051696073103252706210190475236762048499395235541831810 (-196479117994775849001/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_0_5 : ReplayLeaf 36 8 := (decodeReplayLeaf 16 3520356445322867070206957994088411280062804349931207341796710187637389894279995580412450351332980956273087368180360951661295571762686481533663635246419970905175230492351099363547971997682019539070652176501343841584693974521243431480792717246111872 (-202731550466431827/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_0_6 : ReplayLeaf 36 8 := (decodeReplayLeaf 16 3552689569167107157037746129951943080519243389220955607391443091985219631737514025198543545933874739497685691661229535132685234855191357952809048129401925918133576344503827461202269457097116676304288742520377848125808461934916872694333660782657664 (-511483902381194697/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_0_7 : ReplayLeaf 36 8 := (decodeReplayLeaf 16 3644851739026606932283000508491404890231469365705782307290443351150769361991062380347142799298178732350907967144297039379938326218604477673697701118238838561808809513420836082487407020414780399238103898861433871183535471206874256360944288622342276 (-1049505156561766419/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p66_0 : ChartTree 36 8 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.split 1 true
                (.leaf leaf_Hlawka330_advB1Span2Cap64p66_0_0)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p66_0_1))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p66_0_2))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p66_0_3))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p66_0_4))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p66_0_5))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p66_0_6))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p66_0_7)

private theorem support_Hlawka330_advB1Span2Cap64p66_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p66_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p66_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p66_0_0.Valid model_Hlawka330_advB1Span2Cap64p66_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p66_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p66_0_1.Valid model_Hlawka330_advB1Span2Cap64p66_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p66_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p66_0_2.Valid model_Hlawka330_advB1Span2Cap64p66_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p66_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p66_0_3.Valid model_Hlawka330_advB1Span2Cap64p66_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p66_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p66_0_4.Valid model_Hlawka330_advB1Span2Cap64p66_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p66_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p66_0_5.Valid model_Hlawka330_advB1Span2Cap64p66_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p66_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_0_6_valid : leaf_Hlawka330_advB1Span2Cap64p66_0_6.Valid model_Hlawka330_advB1Span2Cap64p66_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p66_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_0_7_valid : leaf_Hlawka330_advB1Span2Cap64p66_0_7.Valid model_Hlawka330_advB1Span2Cap64p66_0 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p66_0_7 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p66_0 : tree_Hlawka330_advB1Span2Cap64p66_0.Valid model_Hlawka330_advB1Span2Cap64p66_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p66_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p66_0_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_0_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_0_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_0_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_0_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_0_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_0_7_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p66_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p66_0.orders model_Hlawka330_advB1Span2Cap64p66_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p66_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p66_0.orders model_Hlawka330_advB1Span2Cap64p66_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p66_0.orders model_Hlawka330_advB1Span2Cap64p66_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p66_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_7_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p66_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p66_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p66_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p66_0.signs i (model_Hlawka330_advB1Span2Cap64p66_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p66_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p66_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p66_0 valid_Hlawka330_advB1Span2Cap64p66_0
private def cap_Hlawka330_advB1Span2Cap64p66_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p66_1_1_valid : cap_Hlawka330_advB1Span2Cap64p66_1_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p66_1_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p66_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p66_1_2_valid : cap_Hlawka330_advB1Span2Cap64p66_1_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p66_1_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p66_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(568489/50000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p66_1_3_valid : cap_Hlawka330_advB1Span2Cap64p66_1_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p66_1_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p66_1_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(5091907/50000000:ℚ),(1125603/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p66_1_4_valid : cap_Hlawka330_advB1Span2Cap64p66_1_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p66_1_4) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p66_1_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p66_1_8_valid : cap_Hlawka330_advB1Span2Cap64p66_1_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p66_1_8) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p66_1 : ChartReplay 128 39 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 25555206664686143615735289905010611952961658671552624779454816864454679334791817311546851756881460927822847291986150807807778168474484976356116250096030750594044807304960186842279468406375107723423775859148915485454416866900016947075099160138008659550045743240933935949926480597081557211343352621639328906711472008354791208779722051748201707385453063020655027670748728585565901632162086889181880668187187934849553813719409875006839740729820885257127069744848452379283331780531063906317891958742260255994631112163205056732171241999441281907620516377715169191254920682402480879814255946979181740099606371055422828930585422553616077523221837396178134874121632118951145762950718309526101742067363964697356324331668535782466982244117746646006721862913752990718541553009445343375214873331042209376360804884223807076639538701914025418053920608710724603494695815368369241458303599846143848086306545008234325506741314224826302139564408396945823481611839084027599102449297644941321235293160099640928014659471439618415054 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p66_0_0,cap_Hlawka330_advB1Span2Cap64p66_1_1,cap_Hlawka330_advB1Span2Cap64p66_1_2,cap_Hlawka330_advB1Span2Cap64p66_1_3,cap_Hlawka330_advB1Span2Cap64p66_1_4,cap_Hlawka330_advB1Span2Cap64p66_0_5,cap_Hlawka330_advB1Span2Cap64p66_0_7,cap_Hlawka330_advB1Span2Cap64p66_0_6,cap_Hlawka330_advB1Span2Cap64p66_1_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p66_1_0 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 3734612824610848753610573470011018730740585041956794481813094782730633790336457510984978027712986965611769654840867442619242431160921284718715825978780771516127533250212707245660346946839465663548638349274177729117403011709583003057983405121077504 (-134418892918342801677/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_1_1 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 3664167934961405174833243366947124175854609764511764904349792073368469574052571136439327160997724447850058209739900434847979583888499289335109486803734356402520826754407910775552648399950784527494418434103758355096700701457021459412591152533438720 (-42202683492241102203/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_1_2 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 3618980390012592288023784774012657294119329455226068935205078510406460457844573573103513459046600283107612726235024706138431969357136982128235598718727531836921259701402880930658583741585938199458137638823740642329666205806289748155790259760242818 (-1042055725471550187/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_1_3 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 3710971353392141704244127787579355151086028282027133544847267289735854800393245286067245492777917208904553267168180951801594476603132404307703887785782543976761489305045584804420769584740286012388444843300323278867540470096682804914474935121785088 (-427417498383046075119/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_1_4 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 3426352783461843299602384582822702333763873568810541208497398856624398574275621802944599262764730266504783542317684786986412208583359204483154775017760850311803926807536258500168314739754858510364354035107418319596276095922757039760150189998387330 (-986590164614321007/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_1_5 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 3427965895969040518248922982736275665616079971477118243601947764802548515723752480639446799896519522999845108888057773395054802768871622712568576319217098320644259191098949796233017293408497795791425838187567846407453101323340810091958967551492226 (-987054648249413973/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_1_6 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 3546743575672037886001101139328939919199923555215899027077245294223479229441265208542146428150986023035403511872376660981673693596511625321502006684681175864759484902161985269961942367544283263305464578741141777079456189442803237693210775798235264 (-1021255715211724131/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_1_7 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 3588501364884663454053739975584636937732774039470613612033911344448227310813804964114585966242793431752010702730923173185462008668110039401064873987504188177960852552717513813779261641696179157753211480379828574240809378238795749473939616965386374 (-516639763808131676493/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_1_8 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 3602984344326742001532593954235574656968351021074142278776754763209868792948994801718664947675349782807467406452908697268730224543756776263471543487275670872059157988974453253263272268729885368279208776910725073632492363300980905092638030684536960 (-518724888998435967/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_1_9 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 3712960739870032307906188304063915667772409231796254906732321393442608773300582719958818885309700858675626853839553622278929197705370400513359700388908688178112086621210718738742104981095444981203225705710451580722193631560897734695257624342245504 (-213823313767858143/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p66_1 : ChartTree 39 9 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 0 false
          (.split 2 true
            (.split 0 true
              (.split 1 false
                (.split 2 false
                  (.split 1 true
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p66_1_0)
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p66_1_1))
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p66_1_2))
                (.leaf leaf_Hlawka330_advB1Span2Cap64p66_1_3))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p66_1_4))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p66_1_5))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p66_1_6))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p66_1_7))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p66_1_8))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p66_1_9)

private theorem support_Hlawka330_advB1Span2Cap64p66_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p66_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p66_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p66_1_0.Valid model_Hlawka330_advB1Span2Cap64p66_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p66_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_1_1_valid : leaf_Hlawka330_advB1Span2Cap64p66_1_1.Valid model_Hlawka330_advB1Span2Cap64p66_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p66_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_1_2_valid : leaf_Hlawka330_advB1Span2Cap64p66_1_2.Valid model_Hlawka330_advB1Span2Cap64p66_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p66_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_1_3_valid : leaf_Hlawka330_advB1Span2Cap64p66_1_3.Valid model_Hlawka330_advB1Span2Cap64p66_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p66_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_1_4_valid : leaf_Hlawka330_advB1Span2Cap64p66_1_4.Valid model_Hlawka330_advB1Span2Cap64p66_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p66_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_1_5_valid : leaf_Hlawka330_advB1Span2Cap64p66_1_5.Valid model_Hlawka330_advB1Span2Cap64p66_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p66_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_1_6_valid : leaf_Hlawka330_advB1Span2Cap64p66_1_6.Valid model_Hlawka330_advB1Span2Cap64p66_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p66_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_1_7_valid : leaf_Hlawka330_advB1Span2Cap64p66_1_7.Valid model_Hlawka330_advB1Span2Cap64p66_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p66_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_1_8_valid : leaf_Hlawka330_advB1Span2Cap64p66_1_8.Valid model_Hlawka330_advB1Span2Cap64p66_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p66_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_1_9_valid : leaf_Hlawka330_advB1Span2Cap64p66_1_9.Valid model_Hlawka330_advB1Span2Cap64p66_1 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p66_1_9 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p66_1 : tree_Hlawka330_advB1Span2Cap64p66_1.Valid model_Hlawka330_advB1Span2Cap64p66_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p66_1_0_valid,leaf_Hlawka330_advB1Span2Cap64p66_1_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_1_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_1_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_1_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_1_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_1_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_1_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_1_8_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_1_9_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p66_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p66_1.orders model_Hlawka330_advB1Span2Cap64p66_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p66_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p66_1.orders model_Hlawka330_advB1Span2Cap64p66_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p66_1.orders model_Hlawka330_advB1Span2Cap64p66_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p66_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_1_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_1_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_1_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_1_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_1_8_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p66_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p66_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p66_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p66_1.signs i (model_Hlawka330_advB1Span2Cap64p66_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p66_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p66_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p66_1 valid_Hlawka330_advB1Span2Cap64p66_1
private def cap_Hlawka330_advB1Span2Cap64p66_2_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(5091907/50000000:ℚ),(568489/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p66_2_2_valid : cap_Hlawka330_advB1Span2Cap64p66_2_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p66_2_2) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p66_2_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p66_2_8_valid : cap_Hlawka330_advB1Span2Cap64p66_2_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p66_2_8) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p66_2 : ChartReplay 128 56 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1001073303859374987921448268250113904901527253538637793219211953382832945872692417904560708252472618189059878342153204877729962271212935323583029305209890476324016707370616282140813520638876372020246382585897780073483920130640071955453285127075124468191971561815525004307970542246991795336838245207411972482205521779674636551123446583406760670082339579451018923235505801721578712563172745607751702697068933868783513975230324890569854969635357065325639857402475776130779182661491578062369733350616310709642529961466268445738186279273762385678719608455698134603079571740143465233343705336266189011630175277537521777501900849987859427687345894903596702710680978128249088260504095317702273005150396248305206475135343000734594308794990574248670477606000973607123187060884045242301013827848691103131895747245064243106827470148169634375820305722542268820364256757723345872637623144565799217815827979456743596948580638560332493762584687383538344980725401742289242901576287683445131077034242159626794402614739149563436542769346355552335693751863646334960816510665991796255297629216497822144599960924494555914708470505302451970594025472141071895595624801737226489946721694243659676387077871548857247849078931763505871734103851975696173850411617394539433970711349852493911915403325264392262445774431378818063100329795257836370697253893452594669956526319811996264397374522162187639729993562925344743244795830230046755921091316333246534322673638768270461320418754 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p66_0_0,cap_Hlawka330_advB1Span2Cap64p66_1_1,cap_Hlawka330_advB1Span2Cap64p66_2_2,cap_Hlawka330_advB1Span2Cap64p66_0_1,cap_Hlawka330_advB1Span2Cap64p66_0_2,cap_Hlawka330_advB1Span2Cap64p66_0_3,cap_Hlawka330_advB1Span2Cap64p66_0_4,cap_Hlawka330_advB1Span2Cap64p66_1_8,cap_Hlawka330_advB1Span2Cap64p66_2_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p66_2_0 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3732291365804813828513843246744835294933897149520012507059831585185127932751317878689186195018738916075384061390109985738203138254095322929421857755658853350276412603406838348767766622795113481215855348408971735022579873583729736257919110068961410 (-214936533961727442753/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_2_1 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3704135857190498578286427604277184673122943560048446218051322728380209552026972682525483970600825060520876080483763902253583851260743947819713524405190030262229539044617316283264403702463159815687634335835981306566452278929692183978054003682627712 (-1066575526105523541/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_2_2 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3702578511163382250419989014179106094703495584787834967698503359306485089204985209649594250424041993738742119840248820832632219765299691505584768325174050531164705398803133821171174160483975688419954277143044889519207470650297790720621748378017922 (-42645084282479529/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_2_3 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3649521745447309600407475531735299240517134537091846480673297270354801012576961742902668703042546172198270028628121414309694794668368948963866362107100408823350101783806485419150682003693654768379277762969101160478489012522248653007741775620735232 (-65678115693719133363/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_2_4 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3659940205435507893017224696543792836789592108012176111826929382014804819519138323459072339037694388449036810705501842498565143207966528397561571678227319423090107762063057716348915325986430367290391807418755548799177783908701838152030637219963010 (-42153990008039410011/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_2_5 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3445587582736083158432249641680814247521163077398464378030921284642654026233943707833766131674863148234205060138843121641932383530999410935136491921481560541893265315955125565418180610534773691481785805165970797605959190431617860832823343604674688 (-124016084870609517/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_2_6 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3191776880442365991979291083134743286960690234702666552728129873548328435220762303977617612371377824764616070351551720954274326275712868273724082258104094929059425590542981409687115072409418308045716146661660625195722983588828837712373734254690434 (-229761493975961043/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_2_7 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3610204006719284883863410696447290471914786366314650367366551247094767693336527800969884905792589097263223570901627427958707226372622249625387135474553294658654601159589090583982372357261095392832317118252982228143932537776111294647102389914050690 (-129941078428007181/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_2_8 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3687915443237753772543051385752621624156280509228575183255314017777685729805673339816892536562344751719851158690412318143976089602718008890933085058539508252458031459722652085233257293027257914290184754566592167091872914977421611596538478427496578 (-530952499290459578589/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_2_9 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3670811152715612330329339834179646996078771029182337287076270836313912630870251862438622816594388873975297350424630562482464575003457150353084178275621166125469740198768675579190176278599208009847432387871146292894525529671394890617004828556218498 (-264244989011070850191/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_2_10 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3724282872095474491230637546191507812914103651198499317580643391549225674942933844234132316074054933487041120153699541292916238655801278118744084957545102468589260629198908233554982605305569360063062250032912786999255789077736151948355719942631554 (-1072376693317937529/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p66_2 : ChartTree 56 9 :=
  .split 2 true
    (.split 1 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.split 1 true
                  (.split 2 false
                    (.split 1 false
                      (.leaf leaf_Hlawka330_advB1Span2Cap64p66_2_0)
                      (.leaf leaf_Hlawka330_advB1Span2Cap64p66_2_1))
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p66_2_2))
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p66_2_3))
                (.leaf leaf_Hlawka330_advB1Span2Cap64p66_2_4))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p66_2_5))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p66_2_6))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p66_2_7))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p66_2_8))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p66_2_9))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p66_2_10)

private theorem support_Hlawka330_advB1Span2Cap64p66_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p66_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p66_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p66_2_0.Valid model_Hlawka330_advB1Span2Cap64p66_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p66_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_2_1_valid : leaf_Hlawka330_advB1Span2Cap64p66_2_1.Valid model_Hlawka330_advB1Span2Cap64p66_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p66_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_2_2_valid : leaf_Hlawka330_advB1Span2Cap64p66_2_2.Valid model_Hlawka330_advB1Span2Cap64p66_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p66_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_2_3_valid : leaf_Hlawka330_advB1Span2Cap64p66_2_3.Valid model_Hlawka330_advB1Span2Cap64p66_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p66_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_2_4_valid : leaf_Hlawka330_advB1Span2Cap64p66_2_4.Valid model_Hlawka330_advB1Span2Cap64p66_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p66_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_2_5_valid : leaf_Hlawka330_advB1Span2Cap64p66_2_5.Valid model_Hlawka330_advB1Span2Cap64p66_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p66_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_2_6_valid : leaf_Hlawka330_advB1Span2Cap64p66_2_6.Valid model_Hlawka330_advB1Span2Cap64p66_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p66_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_2_7_valid : leaf_Hlawka330_advB1Span2Cap64p66_2_7.Valid model_Hlawka330_advB1Span2Cap64p66_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p66_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_2_8_valid : leaf_Hlawka330_advB1Span2Cap64p66_2_8.Valid model_Hlawka330_advB1Span2Cap64p66_2 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p66_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_2_9_valid : leaf_Hlawka330_advB1Span2Cap64p66_2_9.Valid model_Hlawka330_advB1Span2Cap64p66_2 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p66_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_2_10_valid : leaf_Hlawka330_advB1Span2Cap64p66_2_10.Valid model_Hlawka330_advB1Span2Cap64p66_2 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_2) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p66_2_10 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p66_2 : tree_Hlawka330_advB1Span2Cap64p66_2.Valid model_Hlawka330_advB1Span2Cap64p66_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p66_2_0_valid,leaf_Hlawka330_advB1Span2Cap64p66_2_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_2_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_2_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_2_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_2_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_2_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_2_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_2_8_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_2_9_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_2_10_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p66_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p66_2.orders model_Hlawka330_advB1Span2Cap64p66_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p66_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p66_2.orders model_Hlawka330_advB1Span2Cap64p66_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p66_2.orders model_Hlawka330_advB1Span2Cap64p66_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p66_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_1_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_2_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_1_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_2_8_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p66_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p66_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p66_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p66_2.signs i (model_Hlawka330_advB1Span2Cap64p66_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p66_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p66_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p66_2 valid_Hlawka330_advB1Span2Cap64p66_2
private def model_Hlawka330_advB1Span2Cap64p66_3 : ChartReplay 128 47 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 32821874031489255405332815930979435336828778580704787635620128502323437636748207268922031165962180478329180675851633628735058320447967754554722303978724890247989965550798650149121848812202051704597712113334504144157186881699454531764100034046101533484472023946275769292360751466889742061288981335589131561309543245845224037041225393786534533086895124446779719913885166256408018410825340733670233594942438543531650488373230192205232260604148447223764963338383418546344549113327892892782424263570551960142335074254223281688212760245857380703158118596217356344611140751051022522278099546403666157533730209470156659067243352969552918374708305243258483814322534326169237403835618595535516216771955905763178996104328268202592549329395160642838977174185687667239234754872993195534109195126825609722060465438521090079849033160557021924897431325603009234387834200315837715135645613297557809908396104578249925423392355407964661999548251581528065924091030523594515904959410810544078144100196419068518632216588740594165905590332146931383567254842177814251454971597329893069581631550675849738271303645117741125493609733089198081750442284491897263725280308612080710945111127884136636667161207101956852214021482332970999338623976186 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p66_0_0,cap_Hlawka330_advB1Span2Cap64p66_1_1,cap_Hlawka330_advB1Span2Cap64p66_2_2,cap_Hlawka330_advB1Span2Cap64p66_0_1,cap_Hlawka330_advB1Span2Cap64p66_0_2,cap_Hlawka330_advB1Span2Cap64p66_0_3,cap_Hlawka330_advB1Span2Cap64p66_0_4,cap_Hlawka330_advB1Span2Cap64p66_1_8,cap_Hlawka330_advB1Span2Cap64p66_2_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p66_3_0 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3736435562821780745509851164877104735717638393366144045768824741196509354778478726388023135352771053015487091155531827166680734544434294520749999770298126079121319258810715020117471511196185359455794293500301301376044683868468237640760767731060864 (-1075875960478328937/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_3_1 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3698297697991336057157992655011727567321197192911694905588920789124084127754684337255827053709403437267539878754235906317508551288086365849609389273514376106331592589417295542813744637945320502905738911628505687855333569348977267218690244965093504 (-1064894469795956517/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_3_2 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3711562358265118130782407786733135449833812518524979954079956539013820232765784819357180996096960515793197263934221041405199976838066443387765712421215311362961028001280399518303383006119984382973602108476419778140077844856067920237047229043695746 (-213742782898546963611/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_3_3 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3647162023699080686175712700049650430117216071355243773115759004191532861311268513181151904073527005792157354120034282691022324378580815543150730400703772385052899241768599044598937991490255317789164293533643040109552245523492780850971793723801728 (-262542589953823731/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_3_4 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3689812441250045001865908787365170501429247766376039721342307406354556552563639563666407272310469501463281209246613452588425910853910907527561032023008504906614986475517633915518318557114144993342895874141512595886376075637032090592931659570671744 (-4249804874917347/1000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_3_5 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3434904433831217491890249360407723466507636125496508931714525273632062631966207106689655102116181431990340125885579168124623329854420349026766854968975102851618531715703454013770981977490190790172600808946074450326803985999790103987071123809243264 (-494526278707164957/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_3_6 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3215877376732754861120738707983839069216461836705558271577286563711753421696925819496357952762467537389651450159964084519776299797185704019881646112192954169166303438435508795751003374836049657827860522993910640010328068754962211670925695077642370 (-925985515385832969/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_3_7 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3632568579221026891185572557384258531242755876525999828173741209872127177719388505001684569266275575959458282833336047834331644915476943174456363039333313603513413160667652005508399303607062888526657209470640779856019128631305613837018026995335298 (-2107619854628592631359/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_3_8 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3675757308702789299276662774309997758473216235124000494179364918778432844117935484889840231878174695605820751763916269814060085544082866042258722900187806855656682456481143984864397431311560346991812168581099173431624904125975162700890809639100544 (-264601037505195933/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_3_9 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3668906470858564463937316734116471789738669624877194515497093936767252402564727879385099833084457966376407204284181051952230328276547014060076725152827967276056916029399952199474908902947404697523370635482163880707796761080598697557938241482072192 (-528215757760372359/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_3_10 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3721445137062588071856089403732995224138147938230377986818885621003375953672310599380903722223516181616393464822404921872431429992302352504105337674636708275296366589973325797042677931457098363178764012750275184458227413271278511053826752055632002 (-535779797011782831/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p66_3 : ChartTree 47 9 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.split 1 true
                  (.split 2 false
                    (.split 1 false
                      (.leaf leaf_Hlawka330_advB1Span2Cap64p66_3_0)
                      (.leaf leaf_Hlawka330_advB1Span2Cap64p66_3_1))
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p66_3_2))
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p66_3_3))
                (.leaf leaf_Hlawka330_advB1Span2Cap64p66_3_4))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p66_3_5))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p66_3_6))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p66_3_7))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p66_3_8))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p66_3_9))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p66_3_10)

private theorem support_Hlawka330_advB1Span2Cap64p66_3 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p66_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p66_3_0_valid : leaf_Hlawka330_advB1Span2Cap64p66_3_0.Valid model_Hlawka330_advB1Span2Cap64p66_3 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_3) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p66_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_3_1_valid : leaf_Hlawka330_advB1Span2Cap64p66_3_1.Valid model_Hlawka330_advB1Span2Cap64p66_3 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_3) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p66_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_3_2_valid : leaf_Hlawka330_advB1Span2Cap64p66_3_2.Valid model_Hlawka330_advB1Span2Cap64p66_3 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_3) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p66_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_3_3_valid : leaf_Hlawka330_advB1Span2Cap64p66_3_3.Valid model_Hlawka330_advB1Span2Cap64p66_3 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_3) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p66_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_3_4_valid : leaf_Hlawka330_advB1Span2Cap64p66_3_4.Valid model_Hlawka330_advB1Span2Cap64p66_3 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p66_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_3_5_valid : leaf_Hlawka330_advB1Span2Cap64p66_3_5.Valid model_Hlawka330_advB1Span2Cap64p66_3 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p66_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_3_6_valid : leaf_Hlawka330_advB1Span2Cap64p66_3_6.Valid model_Hlawka330_advB1Span2Cap64p66_3 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p66_3_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_3_7_valid : leaf_Hlawka330_advB1Span2Cap64p66_3_7.Valid model_Hlawka330_advB1Span2Cap64p66_3 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p66_3_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_3_8_valid : leaf_Hlawka330_advB1Span2Cap64p66_3_8.Valid model_Hlawka330_advB1Span2Cap64p66_3 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p66_3_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_3_9_valid : leaf_Hlawka330_advB1Span2Cap64p66_3_9.Valid model_Hlawka330_advB1Span2Cap64p66_3 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_3) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p66_3_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_3_10_valid : leaf_Hlawka330_advB1Span2Cap64p66_3_10.Valid model_Hlawka330_advB1Span2Cap64p66_3 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_3) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p66_3_10 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p66_3 : tree_Hlawka330_advB1Span2Cap64p66_3.Valid model_Hlawka330_advB1Span2Cap64p66_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p66_3_0_valid,leaf_Hlawka330_advB1Span2Cap64p66_3_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_3_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_3_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_3_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_3_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_3_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_3_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_3_8_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_3_9_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_3_10_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p66_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p66_3.orders model_Hlawka330_advB1Span2Cap64p66_3.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p66_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p66_3.orders model_Hlawka330_advB1Span2Cap64p66_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p66_3.orders model_Hlawka330_advB1Span2Cap64p66_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p66_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_1_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_2_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_1_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_2_8_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p66_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p66_3.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p66_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p66_3.signs i (model_Hlawka330_advB1Span2Cap64p66_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p66_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p66_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p66_3 valid_Hlawka330_advB1Span2Cap64p66_3
private def model_Hlawka330_advB1Span2Cap64p66_4 : ChartReplay 128 18 3 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 892248830404991343299551215007996991604511978636911323354624991395814132201959472163732982936972020223913179582957802601854789465442667345425772820680572739389691384982783213255836613162064716926735778006962959389968605860493488839802000453128261112106559404915830044300390080033068539850484766017009092169149589112506098945443747504062586576823398392026342787535641518095359107824806186986644399098475299679920178199911518961820181355803821114336893609959296207250 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p66_0_0,cap_Hlawka330_advB1Span2Cap64p66_0_3,cap_Hlawka330_advB1Span2Cap64p66_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p66_4_0 : ReplayLeaf 18 3 := (decodeReplayLeaf 16 3736635707442492699759753968066614823771195465053589006050974849367095313297467543108710037836132756579754847518318862962125081488648165735931458573990809672141571837566421650843285478278898997659117698760850188544720668811399627884427419322159234 (-1075933588545431733/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_4_1 : ReplayLeaf 18 3 := (decodeReplayLeaf 16 3591577846090565025383574440073984967704619516589764341430832021397719130119889715984485759885221374700602928929836926086745161904924481351341970260442056308828635106544612575968096098573127432383596577762208015311941232437200176989270199219806336 (-1034165362715828913/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_4_2 : ReplayLeaf 18 3 := (decodeReplayLeaf 16 3461088033458597752802745594558097863701997694313224435436596367498549939778198906096177754677694224983046118535084439852161610242718733413706785333394275083851049972567104370196910856268423524200097625245970052576688860037620981913521701947945088 (-124573985516232300657/31250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p66_4 : ChartTree 18 3 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p66_4_0)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p66_4_1))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p66_4_2)

private theorem support_Hlawka330_advB1Span2Cap64p66_4 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p66_4.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p66_4_0_valid : leaf_Hlawka330_advB1Span2Cap64p66_4_0.Valid model_Hlawka330_advB1Span2Cap64p66_4 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p66_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_4_1_valid : leaf_Hlawka330_advB1Span2Cap64p66_4_1.Valid model_Hlawka330_advB1Span2Cap64p66_4 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p66_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_4_2_valid : leaf_Hlawka330_advB1Span2Cap64p66_4_2.Valid model_Hlawka330_advB1Span2Cap64p66_4 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_4) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p66_4_2 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p66_4 : tree_Hlawka330_advB1Span2Cap64p66_4.Valid model_Hlawka330_advB1Span2Cap64p66_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB1Span2Cap64p66_4_0_valid,leaf_Hlawka330_advB1Span2Cap64p66_4_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_4_2_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p66_4 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p66_4.orders model_Hlawka330_advB1Span2Cap64p66_4.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p66_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p66_4.orders model_Hlawka330_advB1Span2Cap64p66_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p66_4.orders model_Hlawka330_advB1Span2Cap64p66_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p66_4.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_4_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p66_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p66_4.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p66_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p66_4.signs i (model_Hlawka330_advB1Span2Cap64p66_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p66_4 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p66_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p66_4 valid_Hlawka330_advB1Span2Cap64p66_4
private def model_Hlawka330_advB1Span2Cap64p66_5 : ChartReplay 128 20 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 8442631067750759619513565054440004668960437181621300521824585483351251817508659061905027477807371228519061221897652492565471944666259265521318261799139371697373322364040580785141731319465022786130801142208467088920354619465639173903179162567426603548344140977881701783262366682903582118191337568623781432353838815662684356287161415656609361534118603473361108013999011550145611356430723118297825744573191209677080429783940775914037285389621179816013752730271736471297374559148599544319732337034385546333221715282860872 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p66_0_0,cap_Hlawka330_advB1Span2Cap64p66_0_5,cap_Hlawka330_advB1Span2Cap64p66_0_3,cap_Hlawka330_advB1Span2Cap64p66_1_8,cap_Hlawka330_advB1Span2Cap64p66_0_4,cap_Hlawka330_advB1Span2Cap64p66_0_6,cap_Hlawka330_advB1Span2Cap64p66_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p66_5_0 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3736643417334180699440643740713930435729524622445979502415001542478043043755559727472738070859023656467941063160391250657436654485119011133089494454700363483630516530750427867467423952585069207555829415587927215332167908938276454339648720006619266 (-1075935801394259529/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_5_1 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3393850042000466399919792198634621347625518720006295574805628010568414885053095465231589711554795144737801208150414407862040382864896103158697390203112215318520309360522435634720588059727183360350032667350495201334985507250381563736774547269955712 (-488615641142098797/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_5_2 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3598231274241872388990722267233583193141416841688132704318861250640351857171251381313904416443007733667948687782263465566314868496390260318832615696580455981820492411386843630129859520623929914626462375727382276959979544428079906735313752155783298 (-1036081183287998503401/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_5_3 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3487315652400006286451520270601792046138260204259991498071650098406129113905586236684312503493559935255412467495703907593127686584706549042096131910737046740573979197061030519097171383711190012319173800152309006876962227680361188637443498455130242 (-1004143929599162469/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p66_5_4 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3513018529861864778387335500671810450977810745355389019385997000814219620486701736729461939790385616212867186115355821242454678057885382661830839847506965685619941123390874037073590037365084939164672460200672387118018235581763889783899094634377344 (-10115448598335333/2500000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p66_5 : ChartTree 20 7 :=
  .split 2 false
    (.split 1 true
      (.split 1 false
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p66_5_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p66_5_1))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p66_5_2))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p66_5_3))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p66_5_4)

private theorem support_Hlawka330_advB1Span2Cap64p66_5 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p66_5.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p66_5_0_valid : leaf_Hlawka330_advB1Span2Cap64p66_5_0.Valid model_Hlawka330_advB1Span2Cap64p66_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p66_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_5_1_valid : leaf_Hlawka330_advB1Span2Cap64p66_5_1.Valid model_Hlawka330_advB1Span2Cap64p66_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p66_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_5_2_valid : leaf_Hlawka330_advB1Span2Cap64p66_5_2.Valid model_Hlawka330_advB1Span2Cap64p66_5 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p66_5_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_5_3_valid : leaf_Hlawka330_advB1Span2Cap64p66_5_3.Valid model_Hlawka330_advB1Span2Cap64p66_5 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_5) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p66_5_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p66_5_4_valid : leaf_Hlawka330_advB1Span2Cap64p66_5_4.Valid model_Hlawka330_advB1Span2Cap64p66_5 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p66_5) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p66_5_4 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p66_5 : tree_Hlawka330_advB1Span2Cap64p66_5.Valid model_Hlawka330_advB1Span2Cap64p66_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p66_5_0_valid,leaf_Hlawka330_advB1Span2Cap64p66_5_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_5_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_5_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p66_5_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p66_5 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p66_5.orders model_Hlawka330_advB1Span2Cap64p66_5.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p66_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p66_5.orders model_Hlawka330_advB1Span2Cap64p66_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p66_5.orders model_Hlawka330_advB1Span2Cap64p66_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p66_5.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_1_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p66_0_7_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p66_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p66_5.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p66_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p66_5.signs i (model_Hlawka330_advB1Span2Cap64p66_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p66_5 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p66_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p66_5 valid_Hlawka330_advB1Span2Cap64p66_5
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
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,true,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,true,false]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p66_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p66_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p66_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p66_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p66_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p66_5 p ha hb X h

#print axioms solution
