-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p45
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:06:59.116134+00:00
-- url     : https://prove2.me/submissions/bc9741c7-cca2-4687-9ab9-28f0a9367b30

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
private def cap_Hlawka330_advB1Span2Cap64p45_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p45_0_0_valid : cap_Hlawka330_advB1Span2Cap64p45_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p45_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p45_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p45_0_1_valid : cap_Hlawka330_advB1Span2Cap64p45_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p45_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p45_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p45_0_2_valid : cap_Hlawka330_advB1Span2Cap64p45_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p45_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p45_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p45_0_3_valid : cap_Hlawka330_advB1Span2Cap64p45_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p45_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p45_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p45_0_4_valid : cap_Hlawka330_advB1Span2Cap64p45_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p45_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p45_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p45_0_5_valid : cap_Hlawka330_advB1Span2Cap64p45_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p45_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p45_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p45_0_6_valid : cap_Hlawka330_advB1Span2Cap64p45_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p45_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p45_0 : ChartReplay 128 25 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 41540690517996906351757332203185837685779594307464267292833595474773217450220122380160878893773363470246833897520725665266433430726968934417027223667494457521749479912546204947870448447055340341153561283117321842315999690593030830182409088335311801607887143972646664686423708498540605785809357611732557882797920659067951154915667075264229749892314911808833488156280764000306510562560719829161868755581048643779234976765747689905069743356760685208614383088532439489875083262098763011224926429684351134915556741012116084043873028282962244360071878758806377996163823053345931092711635130229297426632796234286848895554358653451493173321247373863801609 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p45_0_0,cap_Hlawka330_advB1Span2Cap64p45_0_1,cap_Hlawka330_advB1Span2Cap64p45_0_2,cap_Hlawka330_advB1Span2Cap64p45_0_3,cap_Hlawka330_advB1Span2Cap64p45_0_4,cap_Hlawka330_advB1Span2Cap64p45_0_5,cap_Hlawka330_advB1Span2Cap64p45_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p45_0_0 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 445213061911005220871025599320661495879549332190305401919943663495983759143938224989912897511233766276524437345856319223712120739910293433137894988461212307158045049503595605999821725310844639825779470043479019604096440823986849659173486643904768 (-1049025992977498535571/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_0_1 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 965291958415735421441619382010887528400301921236185184814429796564265481562505217272509949602016387892721944412860289439877176488022602409107565801563910931813935192787163902309421937497999939726161410766631650309732060240195076543104774476841089 (-5336518648052101827/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_0_2 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 2884877452847775985146956082741732876889837847253060938912667400970846373736387555657629790585376257280309348329147953562381329332111148791947278832884950235219386094862701288038860234600208685906131182829460422378527288795268621170662153281630338 (-530734334788410585933/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_0_3 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 2170926844161936228760123038883252910986732285025821367023100570215091869117708518605233502345026925115321127278485162396456892747760379886213002568187767458419326271858267787907789749014968018150892021333096653171953155284083442833409993836794115 (-2128140028834183237089/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_0_4 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 1919009884014088028062750206800155550521442830912797683766450608308358001892017132023230523793355059102834590245698443144317653064017265383921175682781981179892452805038468044794897930258158497978399774926922752204301946578063074212323174139552004 (-524916827244613090989/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_0_5 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 2361754347285121516975673512831415486465196499466094491449140143152399420479534864488943070095898738877073296542041007974394076332347736492017072713567421073858633909809973304053713843943745369684158086835049430074786981721417529870289112612184194 (-67110199738926595719/15625000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p45_0 : ChartTree 25 7 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_0_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_0_1))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p45_0_2))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p45_0_3))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p45_0_4)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p45_0_5))

private theorem support_Hlawka330_advB1Span2Cap64p45_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p45_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p45_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p45_0_0.Valid model_Hlawka330_advB1Span2Cap64p45_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p45_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p45_0_1.Valid model_Hlawka330_advB1Span2Cap64p45_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p45_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p45_0_2.Valid model_Hlawka330_advB1Span2Cap64p45_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p45_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p45_0_3.Valid model_Hlawka330_advB1Span2Cap64p45_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p45_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p45_0_4.Valid model_Hlawka330_advB1Span2Cap64p45_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p45_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p45_0_5.Valid model_Hlawka330_advB1Span2Cap64p45_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p45_0_5 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p45_0 : tree_Hlawka330_advB1Span2Cap64p45_0.Valid model_Hlawka330_advB1Span2Cap64p45_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p45_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p45_0_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p45_0_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p45_0_3_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p45_0_4_valid,leaf_Hlawka330_advB1Span2Cap64p45_0_5_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p45_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p45_0.orders model_Hlawka330_advB1Span2Cap64p45_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p45_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p45_0.orders model_Hlawka330_advB1Span2Cap64p45_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p45_0.orders model_Hlawka330_advB1Span2Cap64p45_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p45_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p45_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p45_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p45_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p45_0.signs i (model_Hlawka330_advB1Span2Cap64p45_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p45_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p45_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p45_0 valid_Hlawka330_advB1Span2Cap64p45_0
private def cap_Hlawka330_advB1Span2Cap64p45_1_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p45_1_4_valid : cap_Hlawka330_advB1Span2Cap64p45_1_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p45_1_4) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p45_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p45_1_5_valid : cap_Hlawka330_advB1Span2Cap64p45_1_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p45_1_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p45_1 : ChartReplay 128 34 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 7146513747995358883554590510813031276709016443640887261714308779315302696367167862004782788265997414874892459764183375352528682607718182191035153931304658111931592711776534922533011536268279238464856964614109257846145778927814224189790922528628999742510636803601572238477943005760393505567373958543674064839393631394640841124919026876188800380646809108519166113150436239556976326445659740770210596323683402468950882153807265556954032760961292853117545709638074497619989194806637035770509621398284474757258519487106176154079122666200102681313879404910541196070110918310965535393002737136765062361869686568930264739990171922443724604994372368415204653596792025793638245899218959426856539425643125908965302692301496431320026536281690581383588514390716434322668129788498330409344747004623197874968654063696414306947006510195339807886363809886767824993290243805829159325708344399315520 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p45_0_0,cap_Hlawka330_advB1Span2Cap64p45_0_1,cap_Hlawka330_advB1Span2Cap64p45_0_2,cap_Hlawka330_advB1Span2Cap64p45_0_5,cap_Hlawka330_advB1Span2Cap64p45_1_4,cap_Hlawka330_advB1Span2Cap64p45_1_5,cap_Hlawka330_advB1Span2Cap64p45_0_4,cap_Hlawka330_advB1Span2Cap64p45_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p45_1_0 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 547563567119974659325175670358112074412112757039835988071779295555566789098041626751912593693087463000715427472699609798113768291256738495420214172330298574391656091486284137806480506205358431444536281080913111340007017268827165921850903992205568 (-1055031477652565036379/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_1_1 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 920808592256738601913591267093188405722887781744876974926996679551051661880894289748862098973409354832863723304389626817195999685111359130477620062612448493762769237458702931179356017013026476500479945904040694166519521624308782522838302889345281 (-268781771995906473807/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_1_2 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 3571204248929527472578566754400339567446096527964878577546645416694294437942772445539978250196120233173323149674389711433804509949307830595164608708592158591156929572407811476266262988362904802656138340740166962312664335152615413272432942734499970 (-1028298957878700573/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_1_3 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 3677383158159431692896546900759696927223754234554000906466290191108323954421680756226687059075315769690283433198846566227947051287221093518100352719127521524088741681754835607754644848470602250939184958498791710683856856205674263742748532438929538 (-2132036805135666617139/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_1_4 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 2624838356228983734976113787539673487992018906532215588882313816270983585692598106408246522923832945654332967885677034136079836082993180697413541517415976266043804557728325614365264853773473702779970991076905038544422792361011669871236836548894850 (-537380730094107843/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_1_5 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 2022579698174745682032809695424146648309138800073280065447025543328219496455422822369218711368030117830743071874256638425755994967275988834679823318640720920566518054366006304721151180633629603239917377867447192536639311496258398874369840070766722 (-2099836397011315940337/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_1_6 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 1609673375285074857652513320237930916803991369508871815423192953195861904199162719019983805791067356410048167260091847099518227514653842691389810103969137340094557722333076325925987447931133136089664195554621246052385877990773255056079738005618951 (-215122020318991181541/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p45_1 : ChartTree 34 8 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_1_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_1_1))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p45_1_2))
      (.split 2 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p45_1_3)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p45_1_4)))
    (.split 0 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p45_1_5)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p45_1_6))

private theorem support_Hlawka330_advB1Span2Cap64p45_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p45_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p45_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p45_1_0.Valid model_Hlawka330_advB1Span2Cap64p45_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p45_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_1_1_valid : leaf_Hlawka330_advB1Span2Cap64p45_1_1.Valid model_Hlawka330_advB1Span2Cap64p45_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p45_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_1_2_valid : leaf_Hlawka330_advB1Span2Cap64p45_1_2.Valid model_Hlawka330_advB1Span2Cap64p45_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p45_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_1_3_valid : leaf_Hlawka330_advB1Span2Cap64p45_1_3.Valid model_Hlawka330_advB1Span2Cap64p45_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p45_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_1_4_valid : leaf_Hlawka330_advB1Span2Cap64p45_1_4.Valid model_Hlawka330_advB1Span2Cap64p45_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p45_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_1_5_valid : leaf_Hlawka330_advB1Span2Cap64p45_1_5.Valid model_Hlawka330_advB1Span2Cap64p45_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p45_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_1_6_valid : leaf_Hlawka330_advB1Span2Cap64p45_1_6.Valid model_Hlawka330_advB1Span2Cap64p45_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p45_1_6 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p45_1 : tree_Hlawka330_advB1Span2Cap64p45_1.Valid model_Hlawka330_advB1Span2Cap64p45_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p45_1_0_valid,leaf_Hlawka330_advB1Span2Cap64p45_1_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p45_1_2_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p45_1_3_valid,leaf_Hlawka330_advB1Span2Cap64p45_1_4_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p45_1_5_valid,leaf_Hlawka330_advB1Span2Cap64p45_1_6_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p45_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p45_1.orders model_Hlawka330_advB1Span2Cap64p45_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p45_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p45_1.orders model_Hlawka330_advB1Span2Cap64p45_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p45_1.orders model_Hlawka330_advB1Span2Cap64p45_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p45_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_1_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_1_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p45_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p45_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p45_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p45_1.signs i (model_Hlawka330_advB1Span2Cap64p45_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p45_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p45_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p45_1 valid_Hlawka330_advB1Span2Cap64p45_1
private def model_Hlawka330_advB1Span2Cap64p45_2 : ChartReplay 128 12 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 25002023645700598872195530073287333749452066959383269937998215994318389986140593265756043375351380803820528446787428142752672217155938587864279871886227902290780231006413732359311608661412416666229239664387264116891472030784869604518756345966750766105206904624797914233907717129441178493574031974147703771388522 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p45_0_0,cap_Hlawka330_advB1Span2Cap64p45_1_5,cap_Hlawka330_advB1Span2Cap64p45_0_4,cap_Hlawka330_advB1Span2Cap64p45_0_1,cap_Hlawka330_advB1Span2Cap64p45_0_3,cap_Hlawka330_advB1Span2Cap64p45_1_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p45_2_0 : ReplayLeaf 12 6 := (decodeReplayLeaf 16 2991442325506844993799139609841883288891435672019057131588213721415892522022601437548466370117543577070662279972700628105858832089069781736350304822620110580363339443251769305606977545811453655359073330196800807353842590708151620936219817353085058 (-529659067948044117/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_2_1 : ReplayLeaf 12 6 := (decodeReplayLeaf 16 3575202270567598161984339893674633967592371500552812184834210986647646184078752974584144215936909350129629538316805038069323939046043884308463483735403755779683042012171587373057344271538541600117464048274779881778237612594874154798594654206247041 (-514725074525974716351/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_2_2 : ReplayLeaf 12 6 := (decodeReplayLeaf 16 3458031426061337503225365829705523174106549932382722996654545012429126583998590495907924871867224584987522097685745433346216669352973906874791381756884649573998796399554484270708359363612423790336804891917705330642514678458652147721539023169364098 (-995711777552612757/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_2_3 : ReplayLeaf 12 6 := (decodeReplayLeaf 16 3635077497792191820018225484380664007986527668730365662688428377823948568977506484256351332040322699753370929747171460931354264890920569127035276159678721391370860484628455463673676281191103192999436313311342437943339074245508384938671348239683714 (-261672689441573257197/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p45_2 : ChartTree 12 6 :=
  .split 1 false
    (.split 0 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p45_2_0)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p45_2_1))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p45_2_2))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p45_2_3)

private theorem support_Hlawka330_advB1Span2Cap64p45_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p45_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p45_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p45_2_0.Valid model_Hlawka330_advB1Span2Cap64p45_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p45_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_2_1_valid : leaf_Hlawka330_advB1Span2Cap64p45_2_1.Valid model_Hlawka330_advB1Span2Cap64p45_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p45_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_2_2_valid : leaf_Hlawka330_advB1Span2Cap64p45_2_2.Valid model_Hlawka330_advB1Span2Cap64p45_2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p45_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_2_3_valid : leaf_Hlawka330_advB1Span2Cap64p45_2_3.Valid model_Hlawka330_advB1Span2Cap64p45_2 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p45_2_3 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p45_2 : tree_Hlawka330_advB1Span2Cap64p45_2.Valid model_Hlawka330_advB1Span2Cap64p45_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p45_2_0_valid,leaf_Hlawka330_advB1Span2Cap64p45_2_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p45_2_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p45_2_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p45_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p45_2.orders model_Hlawka330_advB1Span2Cap64p45_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p45_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p45_2.orders model_Hlawka330_advB1Span2Cap64p45_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p45_2.orders model_Hlawka330_advB1Span2Cap64p45_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p45_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_1_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_1_4_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p45_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p45_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p45_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p45_2.signs i (model_Hlawka330_advB1Span2Cap64p45_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p45_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p45_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p45_2 valid_Hlawka330_advB1Span2Cap64p45_2
private def model_Hlawka330_advB1Span2Cap64p45_3 : ChartReplay 128 12 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 25002023645700598872195530073287333749452066959383269937998215994318389986140593265756043375351380803820528446787428142752672217155938587864279871886227902290780231006413732359311608661412416666229239664387264116891472030784869604518756345966750766105206904624797914233907717129441178493574031974147703771388522 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p45_0_0,cap_Hlawka330_advB1Span2Cap64p45_1_5,cap_Hlawka330_advB1Span2Cap64p45_0_1,cap_Hlawka330_advB1Span2Cap64p45_0_3,cap_Hlawka330_advB1Span2Cap64p45_0_4,cap_Hlawka330_advB1Span2Cap64p45_1_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p45_3_0 : ReplayLeaf 12 6 := (decodeReplayLeaf 16 2991442325506844993799128042680708420033852381335828420093429230167281810538622051824878991505341625140660928756912890206246902017324609638705820913389108054077377011098103628379506719306890752847002097641008798243005371164095296877365676041502850 (-26482953605005323/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_3_1 : ReplayLeaf 12 6 := (decodeReplayLeaf 16 3575202244520666783547362866905513434660977706322952016010167848985260286035077721164528250837032536104012696343432900618991598130607764480249097220097278102443670040254328231758782657797032014578013207372140675115406269711995148904506562204483713 (-514725078475666462149/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_3_2 : ReplayLeaf 12 6 := (decodeReplayLeaf 16 3458031426061337503225354262544348305246398215966316368693330545190653010854708377441951344213147343698348484993643578998572305792737255139891810914308564874746588083750477045047744415439910925578348995848067175017952863005220522511588962404114562 (-99571177325458101/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_3_3 : ReplayLeaf 12 6 := (decodeReplayLeaf 16 3635077497792191820018219700800076573555809704088867869519925515556899330015904701059439283448841297568178080658098157779678241532682315662581008441990591633300389642302798057501460633713432474807025414637715614774328801977656309894695181884182658 (-523345375479146217/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p45_3 : ChartTree 12 6 :=
  .split 1 false
    (.split 0 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p45_3_0)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p45_3_1))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p45_3_2))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p45_3_3)

private theorem support_Hlawka330_advB1Span2Cap64p45_3 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p45_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p45_3_0_valid : leaf_Hlawka330_advB1Span2Cap64p45_3_0.Valid model_Hlawka330_advB1Span2Cap64p45_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p45_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_3_1_valid : leaf_Hlawka330_advB1Span2Cap64p45_3_1.Valid model_Hlawka330_advB1Span2Cap64p45_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p45_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_3_2_valid : leaf_Hlawka330_advB1Span2Cap64p45_3_2.Valid model_Hlawka330_advB1Span2Cap64p45_3 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p45_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_3_3_valid : leaf_Hlawka330_advB1Span2Cap64p45_3_3.Valid model_Hlawka330_advB1Span2Cap64p45_3 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p45_3_3 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p45_3 : tree_Hlawka330_advB1Span2Cap64p45_3.Valid model_Hlawka330_advB1Span2Cap64p45_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p45_3_0_valid,leaf_Hlawka330_advB1Span2Cap64p45_3_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p45_3_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p45_3_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p45_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p45_3.orders model_Hlawka330_advB1Span2Cap64p45_3.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p45_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p45_3.orders model_Hlawka330_advB1Span2Cap64p45_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p45_3.orders model_Hlawka330_advB1Span2Cap64p45_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p45_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_1_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_1_4_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p45_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p45_3.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p45_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p45_3.signs i (model_Hlawka330_advB1Span2Cap64p45_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p45_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p45_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p45_3 valid_Hlawka330_advB1Span2Cap64p45_3
private def cap_Hlawka330_advB1Span2Cap64p45_4_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3620062366633/5000000000000:ℚ),(13825311/50000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p45_4_7_valid : cap_Hlawka330_advB1Span2Cap64p45_4_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p45_4_7) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p45_4_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909255266633/5000000000000:ℚ),(24705397/50000000:ℚ),(17161367/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p45_4_8_valid : cap_Hlawka330_advB1Span2Cap64p45_4_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p45_4_8) (p:=(67/20:ℚ)) (caps:=![⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p45_4 : ChartReplay 128 111 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 256856354557740236625714012531004873058677846709401607830685094012883654500844572312070436318897541314205023701411027387586273860014616615603846291717274139456880618292030058054261004289431770332327316659440711897668157597107358872681135650396852704534526520666651724450176297494993125544659522499312303858705298840232640767703306310362618973581520006195236209557733699642889817978726313763098006711078346417310090113285878938256592535103193289360784025206979174185945988310690646545331373598407164769782253530514680689805606733208056209738088362560766538150268186702678364839597929912734780017124050429895900852669204828506004301872789355527892258648417481400029115244964905601350160002859057459473526293063604991812772058603680643631508848790747608789687325874370085969920166730439885664797269156677130331887102192505737007075344552558953154673698768721905193557635525268145109064507620531151330256738372360718376372886068706282216610263845037964997431473757601321243810958182818011521244502300506434235482415324675419252162113324503616995020208150686769524104798727549299150351460484777951790852851401600495916996692896265351194175527526398945861430340981002564798515984019741605694978519558989638443974703820125634764342124713627302295040436056242895115214614209214779668607597085616157528876865975782705819205170328010977464260091811936822421611659605218551481020112490643499723814159234686573504467539842359890025672244458201656294908460017654172520271492870165020731727222958394571166161704696183697736771297868367490319491332284957157415073604554552144430330791734423683824048367447817672004386376170889944476834757291424385133385188778586495419965079052949081689509012417339856791499506766455314587282152327795276194183302716206809439465114015075734909691419181392222337336595473142047306540772786400304175645010066611597208949324914461970269220020531670311955949489721298241252082850220601717219271078393156779438752226220339396404251964485833967891673720447448784583708124818812404438992387876137140918882666958736569927554088880811718827681117914583022719137797656270647083736029176159450311944735922436156406408920762891955903311226608590934946210142929381353584578358547277334196866527491283691256797827889828250999109700940958848626170406872122692637460398974978671289421684364146830151587688963346509181512234719001297064944395835672461762489271807043726484618914208897955259573034518377252657793110714687273357065672944909379732632715847073626113173063338623248409823324184162397985250177052518546704335552113323421456827865884304876472393546027908105019116553548487315269389024218377096569379012186112943917488425280315993892919078524798558975619254365434858978509428255397557263090122723620302827280207048818332136782611572991711035247165698803072138354068145696263771139627770394712352659926847887037420373669363648039905949875879436463418619707420170692 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p45_0_0,cap_Hlawka330_advB1Span2Cap64p45_0_1,cap_Hlawka330_advB1Span2Cap64p45_0_5,cap_Hlawka330_advB1Span2Cap64p45_0_6,cap_Hlawka330_advB1Span2Cap64p45_0_3,cap_Hlawka330_advB1Span2Cap64p45_1_5,cap_Hlawka330_advB1Span2Cap64p45_1_4,cap_Hlawka330_advB1Span2Cap64p45_4_7,cap_Hlawka330_advB1Span2Cap64p45_4_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p45_4_0 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 306567199703438740985043570025586917187834383524739722555160721104012820832602062818834242180056397350299022250292576849547780407414738372833932339274569981416506289819640107573986767521584479119735650927286698147982474365190804428831368514371840 (-1056538393532530243701/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_1 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 1477694980524829295704756033888874774515475629893291499533604156070874323864603147590202362100560627825098135041523007765360569762104327002542004989897811701261515380723130609171812065090470012351000471589820170205351693249469236555346907418484866 (-2136114738227558109411/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_2 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 391749000328968365455408570876461417556056200821119165352033486618833803676112847972675067400522885764341205114737494776441871232923298526146865823993281914984961802392360776744468258450169377828736306544050155179824649560108723812032951283728641 (-2125772687273387541111/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_3 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 1817685966511537124703466201684379108345578183187280044433712082421932146430895817327778027380478651289019241128891281450924126409773304011255809183461948172267362209223082182392374602313515767328550928103477227818273892772791527068561734105292930 (-423771599277838608627/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_4 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 1261196273008340567071161464108262823117105372580283703304939867022853448100685250511207594321336856511597255063344298818563401195032106801118923050402675864416699915170999275642293415164381074903239665180293777915170831528434780974661468307325185 (-26604621621647903229/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_5 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 587783910161056574046162878388694356721587774949364093634334542469973949805383737177517551100816429268875882303341255762556628028967152265404849273174976737232282352896841171891831886223252599171922333452989964873445849118318277653825324285034753 (-428550620164152480831/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_6 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 998166780291853008074943264602217303919453710551648759662895317251083170861621036265407319500784201220891273860641327292767282275014014340712822829858699112207470061364393374260518961616787967927437077515098868564866437697089399033312923503849729 (-133780601697253186593/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_7 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 475561383537277323123896430750767555731097793680976774584151499311636032532654527243238893442839751947231198543389664454461590899553692618327191195412006970252672242244033484079165554515180959405286812524859013055549694669135657595040407592165633 (-532537840713452448909/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_8 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 749599455519272503433483907056253386343825029885681420576224372040024847110701287541431106865843662860079774959075680026778212278332788237477438653039087931468062936239118352334141846795500300081090812216463197012246875975929442318780951687180545 (-537029423618481996393/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_9 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 2269161699790730633175299300230209171820562377555317441662126752507998600163223589757585034778189626701773381453303712960978856815214402616940884494919475517019458809096139238035503429642646519572489084681041344698426918156288330566474523525337218 (-1059315694617614721237/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_10 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 780775704906339536022485630209983258163584881852670982088934535118483327988393346614002414233785860638019154446999716350583418710947845962956341244728846667405925668048310592536449441794780100843512421159902829013847192186032536300415031190225153 (-6484456289786733333/1562500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_11 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 1295364950153750629124081994265889682861910183237367993902578608811255181215528930963757012048812022300578287816833827137822878559948383576202171487899555778753224023242976327057672938971406240634166018845763534682584857112755414389949676261277826 (-26685476091909485913/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_12 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 2137237638929340001868884421797587989974100727749646375251347896018661323626589376376022635428414664879638112225010950239805692621614055748740785690606938271996773714157992118161145593095588648040667900570843017421179303651494852321466561078481025 (-525596677070210367/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_13 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 2909647120852208088837170042800379760513007516017880651333708543428832993800893114182165222422568106181745122544848852771658227527385672169283012152938981512702268606159484249272806915218173941546379187493437844691926174501436624687969414798639363 (-1052178895500009667467/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_14 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 2791970861689479954225085610698839327892901379850922781964967006215442774006418941779596592441582242187474753033902798571839506986797092981349225794278507739561511194011050570395976859940513912965957301950015106910512739936018014278024592921985283 (-522187970034760071/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_15 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 1222905043845939586526272007087085110570741355755799489377797998801106279641377822726297694403739929499742129934813681327101340043442544458793827073207680164613787383844884602784296006718962840312747831152177269308185068425004512071901853575495809 (-2135736762654528180009/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_16 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 1592955204473687299816257173538086703864390207364446068404794480633907173754669677206898115023150524232716007259884981942768947093307517517717156798120096969007641107052925890634156681858085276993059757441099267912119296005383655627442874887147783 (-1061200429329513368253/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_17 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 862881753640046562268698907062859014342595340786011767900958579392160891167434204697147724642409378739947899770068883810109334856596353704203899206450035093569530460609163701936523861752623734957381972522573330771429088543053936861687723715154049 (-853778206469617647/200000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_18 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 2431286318036682534059047702976917322869150153176925968119382825941599059069295615404714771367698489260291510390969194384022731199970147792521236966203124960742690486361889041314352278949582608902255229646409001729834779201159792947752915845550209 (-33260854270364051139/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_19 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 2077241840459395499210283883757165385897327485640471243426260627275972149565639875590213928838104535860391414132217077577440883805275086350181215480871939558300125193505432555522654600400163062941505399170427144241169950126823501758222954674290817 (-1039528223596964768007/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_20 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 931882080475242734656695666039439514051520187422904944175119153811880382232760264772858119441241268053799361329427016257522418207647580370051617207550327109582627380401877141926950157258408643591026711858713265827678533966656291682139154040750339 (-267866406462109761/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_21 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 1371104790248459608464982102939694668873449686354824607076817282619016579039049070657356095160142509654963134804250065736754743000250554462470101669373999156888841281690109629702244568670442868111409015278890784557990943060690613167977066060579075 (-21501567737814831/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_4_22 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 1514359578822646445339885887159912933933307201731331909645555286330904384392594482040992034648264665419243201712295035702917625496864239045479968957466283020825703937008637416227311152523949963978015515167797535247456961353358184351493474932658435 (-2088767958819891071991/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p45_4 : ChartTree 111 9 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_1))
        (.split 2 false
          (.split 2 true
            (.split 1 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_2)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_3))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_4))
          (.split 2 true
            (.split 1 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_5)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_6))
            (.split 1 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_7)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_8)))))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_9)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_10)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_11))))
    (.split 2 false
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_12)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_13)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_14)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_15)
        (.split 2 true
          (.split 1 true
            (.split 1 false
              (.split 0 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_16)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_17))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_18))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_19))
          (.split 1 true
            (.split 1 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_20)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_21))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p45_4_22)))))

private theorem support_Hlawka330_advB1Span2Cap64p45_4 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p45_4.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_0_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_0.Valid model_Hlawka330_advB1Span2Cap64p45_4 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p45_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_1_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_1.Valid model_Hlawka330_advB1Span2Cap64p45_4 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p45_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_2_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_2.Valid model_Hlawka330_advB1Span2Cap64p45_4 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p45_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_3_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_3.Valid model_Hlawka330_advB1Span2Cap64p45_4 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p45_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_4_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_4.Valid model_Hlawka330_advB1Span2Cap64p45_4 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p45_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_5_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_5.Valid model_Hlawka330_advB1Span2Cap64p45_4 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p45_4_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_6_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_6.Valid model_Hlawka330_advB1Span2Cap64p45_4 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p45_4_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_7_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_7.Valid model_Hlawka330_advB1Span2Cap64p45_4 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p45_4_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_8_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_8.Valid model_Hlawka330_advB1Span2Cap64p45_4 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p45_4_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_9_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_9.Valid model_Hlawka330_advB1Span2Cap64p45_4 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p45_4_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_10_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_10.Valid model_Hlawka330_advB1Span2Cap64p45_4 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p45_4_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_11_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_11.Valid model_Hlawka330_advB1Span2Cap64p45_4 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p45_4_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_12_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_12.Valid model_Hlawka330_advB1Span2Cap64p45_4 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p45_4_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_13_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_13.Valid model_Hlawka330_advB1Span2Cap64p45_4 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p45_4_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_14_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_14.Valid model_Hlawka330_advB1Span2Cap64p45_4 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p45_4_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_15_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_15.Valid model_Hlawka330_advB1Span2Cap64p45_4 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p45_4_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_16_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_16.Valid model_Hlawka330_advB1Span2Cap64p45_4 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p45_4_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_17_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_17.Valid model_Hlawka330_advB1Span2Cap64p45_4 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p45_4_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_18_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_18.Valid model_Hlawka330_advB1Span2Cap64p45_4 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p45_4_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_19_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_19.Valid model_Hlawka330_advB1Span2Cap64p45_4 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p45_4_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_20_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_20.Valid model_Hlawka330_advB1Span2Cap64p45_4 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p45_4_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_21_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_21.Valid model_Hlawka330_advB1Span2Cap64p45_4 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p45_4_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_4_22_valid : leaf_Hlawka330_advB1Span2Cap64p45_4_22.Valid model_Hlawka330_advB1Span2Cap64p45_4 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p45_4_22 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p45_4 : tree_Hlawka330_advB1Span2Cap64p45_4.Valid model_Hlawka330_advB1Span2Cap64p45_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p45_4_0_valid,leaf_Hlawka330_advB1Span2Cap64p45_4_1_valid⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p45_4_2_valid,leaf_Hlawka330_advB1Span2Cap64p45_4_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p45_4_4_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p45_4_5_valid,leaf_Hlawka330_advB1Span2Cap64p45_4_6_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p45_4_7_valid,leaf_Hlawka330_advB1Span2Cap64p45_4_8_valid⟩⟩⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p45_4_9_valid,⟨leaf_Hlawka330_advB1Span2Cap64p45_4_10_valid,leaf_Hlawka330_advB1Span2Cap64p45_4_11_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p45_4_12_valid,⟨leaf_Hlawka330_advB1Span2Cap64p45_4_13_valid,leaf_Hlawka330_advB1Span2Cap64p45_4_14_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p45_4_15_valid,⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p45_4_16_valid,leaf_Hlawka330_advB1Span2Cap64p45_4_17_valid⟩,leaf_Hlawka330_advB1Span2Cap64p45_4_18_valid⟩,leaf_Hlawka330_advB1Span2Cap64p45_4_19_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p45_4_20_valid,leaf_Hlawka330_advB1Span2Cap64p45_4_21_valid⟩,leaf_Hlawka330_advB1Span2Cap64p45_4_22_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p45_4 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p45_4.orders model_Hlawka330_advB1Span2Cap64p45_4.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p45_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p45_4.orders model_Hlawka330_advB1Span2Cap64p45_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p45_4.orders model_Hlawka330_advB1Span2Cap64p45_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p45_4.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_1_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_1_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_4_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_4_8_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p45_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p45_4.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p45_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p45_4.signs i (model_Hlawka330_advB1Span2Cap64p45_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p45_4 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p45_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p45_4 valid_Hlawka330_advB1Span2Cap64p45_4
private def model_Hlawka330_advB1Span2Cap64p45_5 : ChartReplay 128 34 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 9220656048036396498378392659935825729118333632727379381418609399836520896227670722331299000558552623136584276302356524063367974580890074153891658564593417782404313352881337300515380489375128307650189405012589756916182208668261769553518707400397021287527467158605233970648740098484254827764863984612121771241518726722819202726065720857705377159570062736434968331873411507995892472299828794578869709288897472469143266798050015076647892214311019454158763194010306382792078634653064904560248308081158673424532900732456080984300912014260194181696319207097804923797635153681478271037574326319903798583568471597369464649248236000945264665109017557309871177745159059371538914768141643884391858470844466092035884435575722725975439096084797121632602110827291763100701409058955689873872279428816379144656718802168450684140419216083122608307848449697981268978557635209123183784804270086533684 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p45_0_0,cap_Hlawka330_advB1Span2Cap64p45_0_1,cap_Hlawka330_advB1Span2Cap64p45_0_5,cap_Hlawka330_advB1Span2Cap64p45_1_4,cap_Hlawka330_advB1Span2Cap64p45_0_4,cap_Hlawka330_advB1Span2Cap64p45_0_6,cap_Hlawka330_advB1Span2Cap64p45_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p45_5_0 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 491056156028749859656695209257368751715393704603087519496881682714873188559656518115799905420965265790716802297774132429654422801650449268871394664006215618713415973586523265224953451944737281146689682103390515795705453314879896217562191628128512 (-1060297048078044246933/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_5_1 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 549282404121637703017984350126454773986404622244829420254439885651747015602101496597503022370135931788322441306338875658037048488793109252090204652965048283734814434135117167212427155342104771156426888061860303872830442028758575763256763445813378 (-16701518466936186447/3906250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_5_2 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 3157779696293151469553505205921057499441162222313086256807508885573342264837003902241421713610794988254248605797971393384851361753972159859184149363992447598139712355453693995555770678289295832346501544852516500244989305928561367483542347017105538 (-409481767392540921/97656250000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_5_3 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 3580042389497133333276001153295125080436259460216931688055350393628625709018502095207052882542882854150634354410292955908750067202171923635287312357296779458467317845476661984795368939976769428698551321023323973562143666833541880971012390014910594 (-41482931475932967/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_5_4 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 1220694623108371148693756266933009483435025638786740456675248778139763219147568589175493007098016881561528794364574117119966599188028286302907874076618282099932537552737809907007219501649273177884806889114131809550551989273872364528779527584362626 (-1052891808677639795667/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_5_5 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 2154768161436558309887069859371534625206343508388162873587921635072090780251415271373394921083868501344546022106801566891924347881169129038255744879638609668643642614914538953874457348500556932092139710721792852148513245543230465349688904697397378 (-1036199375231622058311/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_5_6 : ReplayLeaf 34 7 := (decodeReplayLeaf 16 1855874414482718280828922280106987178198163627685238303959718342092329872657844262935578920495650357312898977864754673102408442487143968054244709605626656274012716227477349861293007022048200754658903885743746669404674841364444752622511834027380998 (-2152200977578756724649/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p45_5 : ChartTree 34 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_5_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_5_1))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p45_5_2))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p45_5_3)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_5_4)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_5_5))))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p45_5_6)

private theorem support_Hlawka330_advB1Span2Cap64p45_5 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p45_5.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p45_5_0_valid : leaf_Hlawka330_advB1Span2Cap64p45_5_0.Valid model_Hlawka330_advB1Span2Cap64p45_5 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p45_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_5_1_valid : leaf_Hlawka330_advB1Span2Cap64p45_5_1.Valid model_Hlawka330_advB1Span2Cap64p45_5 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p45_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_5_2_valid : leaf_Hlawka330_advB1Span2Cap64p45_5_2.Valid model_Hlawka330_advB1Span2Cap64p45_5 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p45_5_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_5_3_valid : leaf_Hlawka330_advB1Span2Cap64p45_5_3.Valid model_Hlawka330_advB1Span2Cap64p45_5 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p45_5_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_5_4_valid : leaf_Hlawka330_advB1Span2Cap64p45_5_4.Valid model_Hlawka330_advB1Span2Cap64p45_5 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p45_5_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_5_5_valid : leaf_Hlawka330_advB1Span2Cap64p45_5_5.Valid model_Hlawka330_advB1Span2Cap64p45_5 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p45_5_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_5_6_valid : leaf_Hlawka330_advB1Span2Cap64p45_5_6.Valid model_Hlawka330_advB1Span2Cap64p45_5 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_5) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p45_5_6 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p45_5 : tree_Hlawka330_advB1Span2Cap64p45_5.Valid model_Hlawka330_advB1Span2Cap64p45_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p45_5_0_valid,leaf_Hlawka330_advB1Span2Cap64p45_5_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p45_5_2_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p45_5_3_valid,⟨leaf_Hlawka330_advB1Span2Cap64p45_5_4_valid,leaf_Hlawka330_advB1Span2Cap64p45_5_5_valid⟩⟩⟩,leaf_Hlawka330_advB1Span2Cap64p45_5_6_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p45_5 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p45_5.orders model_Hlawka330_advB1Span2Cap64p45_5.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p45_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p45_5.orders model_Hlawka330_advB1Span2Cap64p45_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p45_5.orders model_Hlawka330_advB1Span2Cap64p45_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p45_5.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_1_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_3_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p45_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p45_5.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p45_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p45_5.signs i (model_Hlawka330_advB1Span2Cap64p45_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p45_5 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p45_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p45_5 valid_Hlawka330_advB1Span2Cap64p45_5
private def model_Hlawka330_advB1Span2Cap64p45_6 : ChartReplay 128 64 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1064859231390883443026914271708743983259521991904640417837188658317213049955814550382643748294704154811642604585522801704563627749734092627367739053607801761809486723882267580903337312384692844442180221348216688843820169482843997474894306397079026223212487109374676581331862259975048231411385268577610473914681699280819825883966691691217146758361159441157189425874576145198037051540434671871051457545005157265593580865569991864759613958323874694236736286298136140987634486027618076464545333855471609519307275978853390565050157269642587670842479102876502849497963487846277215036091773216460486663580900232418086638270478250614778004210739429246640400172400719684705653902827308348143916807683061237508612026761356661171932342338972509710825175438485886987398984443556856299301280941730719740364101224701523843779119807834578692457618780301474879233290607003410730184715579502258580788292152992366013866767497659744174829922949478883137046662686426264496233964386951518250949381957713388434063998653282102723817917417574708735202766597503784856790474299369726741712422857485623121162954546646832880202450754726901590602390223645126624000904756455635898056805187573145192964261749857756563952795214348716583903627417243099181653829666222870945135434217601739139285921076204788425582427876001207719095882247973373171154171488847330240762594330318776583551441924827534361649742340975141196550320872693001071405503854624032604069967325895808953061042343663597997693151588625144625828607330869512662300220409713359931800300329248392874169481123450358213997336282898894146377515208707423288374065341170284097472942037098961057394686852596999042455860113817124207244 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p45_0_0,cap_Hlawka330_advB1Span2Cap64p45_0_1,cap_Hlawka330_advB1Span2Cap64p45_1_5,cap_Hlawka330_advB1Span2Cap64p45_0_2,cap_Hlawka330_advB1Span2Cap64p45_1_4,cap_Hlawka330_advB1Span2Cap64p45_0_3,cap_Hlawka330_advB1Span2Cap64p45_0_5,cap_Hlawka330_advB1Span2Cap64p45_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p45_6_0 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 435705150549934362056063404545663472766328468607618017866997648171674571238613157863780641708686450569242584226291903990806932362605970863191643641275364336458054538332201804020842698345246638925075067358296585667372267502069304399545319004176640 (-528785589667695844509/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_6_1 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 1465724956928280024924706493391254211588068577158399620348957919934179990789464327033462164718802208373774706868227231673482830211044593350541512128428108179008798396306568188167521692202121907961666998660265587592457541102525574787919420645511298 (-2126227055698094718687/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_6_2 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3299972160771068525845804627658187920645915787512620369122611989786071711085390300199402073661562850435342965432734325743600262526322590258681362332290493657845411775339598340946069206537471729529129486342299372165636018947522425495959829903200386 (-2122031324009683711779/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_6_3 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 2184960357756147523039064877976337147090541408985016565679513755142730278065581111266882524769966757395457671325435223955409368479811921258235764628106933802600687740081643193634989605676198136067584469380003939547289454946889133822979619448279299 (-427377022509015198573/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_6_4 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 2564042578355614041894115088149093836991036984208580646341881481878676612469541363001159472117303636336645919600446950624840732375200578325674634114926375935041114406779708001359032629337697314523567282266905967015140065394505050655088166914490629 (-133887155840918840607/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_6_5 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 1532448860101794062960246983886461983316295985958825584741005214768760655611169227020026829859053533506333474154146611414757540685391442642580214821523888481716467933290660289552928850154067652663795888601179393183412235298027936841749382102556805 (-265735321813752063867/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_6_6 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3614071429043423857640783753173338863991307582014768484861714020763180138635071839897595734696591711828256191304949346576143553038040219267418130505504648637295927273620975076926287330052078270584946822011233010575172576864713243203113292876415106 (-1056470095024963953/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_6_7 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 2483801594096327995922581983419754745505012419745889027062554312737645491313288205594728842032427077715233024208709407202781272894480389565295371017195149782071856118057701807060334430053865259802190126053769786189389789323402887703237488603038215 (-208307784600664671/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_6_8 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 2253915597353127435644191033105394020396639890508092271975408549124931663137714155055103771194323064445442044617666712569982946187344510684185510640808089487391071179126838954494600894273815026178572590796898637357096273311220997754447567970128002 (-134398427909930563539/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_6_9 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 2449447723268817893839497735954558138278149700845368416880062061498755108644710037984041098715757519114234115124017784398833388537091976367948433377376517730724938688082559965978716425890964465328834101057443864363049704109911169438552434265661568 (-2035598261034827751453/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_6_10 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3513165564789496767568885216234747403081065620098521604467928887281334103724055197101169740297722850649491630386883436670134494778858615138989922077167431549477316945323456346439094077505259579883007372315329565732555484407169817458685402698125442 (-8092697698954847703/2000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p45_6_11 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 875332916153017784323042468834133506684451611033627019539656597878390657284445043415511044507435947897022027533142449069319966389475540835993297845604999819100858557918397945146842667764647772007848990422424904227135459099390674807927763752190471 (-2132732828312490495471/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p45_6 : ChartTree 64 8 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_6_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_6_1))
        (.split 2 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_6_2)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_6_3)))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p45_6_4))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p45_6_5)
      (.split 2 false
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_6_6)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_6_7))
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p45_6_8)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p45_6_9))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p45_6_10))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p45_6_11))))

private theorem support_Hlawka330_advB1Span2Cap64p45_6 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p45_6.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p45_6_0_valid : leaf_Hlawka330_advB1Span2Cap64p45_6_0.Valid model_Hlawka330_advB1Span2Cap64p45_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p45_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_6_1_valid : leaf_Hlawka330_advB1Span2Cap64p45_6_1.Valid model_Hlawka330_advB1Span2Cap64p45_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p45_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_6_2_valid : leaf_Hlawka330_advB1Span2Cap64p45_6_2.Valid model_Hlawka330_advB1Span2Cap64p45_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p45_6_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_6_3_valid : leaf_Hlawka330_advB1Span2Cap64p45_6_3.Valid model_Hlawka330_advB1Span2Cap64p45_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p45_6_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_6_4_valid : leaf_Hlawka330_advB1Span2Cap64p45_6_4.Valid model_Hlawka330_advB1Span2Cap64p45_6 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_6) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p45_6_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_6_5_valid : leaf_Hlawka330_advB1Span2Cap64p45_6_5.Valid model_Hlawka330_advB1Span2Cap64p45_6 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_6) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p45_6_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_6_6_valid : leaf_Hlawka330_advB1Span2Cap64p45_6_6.Valid model_Hlawka330_advB1Span2Cap64p45_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p45_6_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_6_7_valid : leaf_Hlawka330_advB1Span2Cap64p45_6_7.Valid model_Hlawka330_advB1Span2Cap64p45_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p45_6_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_6_8_valid : leaf_Hlawka330_advB1Span2Cap64p45_6_8.Valid model_Hlawka330_advB1Span2Cap64p45_6 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p45_6_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_6_9_valid : leaf_Hlawka330_advB1Span2Cap64p45_6_9.Valid model_Hlawka330_advB1Span2Cap64p45_6 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p45_6_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_6_10_valid : leaf_Hlawka330_advB1Span2Cap64p45_6_10.Valid model_Hlawka330_advB1Span2Cap64p45_6 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p45_6_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p45_6_11_valid : leaf_Hlawka330_advB1Span2Cap64p45_6_11.Valid model_Hlawka330_advB1Span2Cap64p45_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p45_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p45_6_11 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p45_6 : tree_Hlawka330_advB1Span2Cap64p45_6.Valid model_Hlawka330_advB1Span2Cap64p45_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p45_6_0_valid,leaf_Hlawka330_advB1Span2Cap64p45_6_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p45_6_2_valid,leaf_Hlawka330_advB1Span2Cap64p45_6_3_valid⟩⟩,leaf_Hlawka330_advB1Span2Cap64p45_6_4_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p45_6_5_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p45_6_6_valid,leaf_Hlawka330_advB1Span2Cap64p45_6_7_valid⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p45_6_8_valid,leaf_Hlawka330_advB1Span2Cap64p45_6_9_valid⟩,leaf_Hlawka330_advB1Span2Cap64p45_6_10_valid⟩,leaf_Hlawka330_advB1Span2Cap64p45_6_11_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p45_6 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p45_6.orders model_Hlawka330_advB1Span2Cap64p45_6.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p45_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p45_6.orders model_Hlawka330_advB1Span2Cap64p45_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p45_6.orders model_Hlawka330_advB1Span2Cap64p45_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p45_6.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_1_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_1_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p45_0_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p45_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p45_6.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p45_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p45_6.signs i (model_Hlawka330_advB1Span2Cap64p45_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p45_6 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p45_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p45_6 valid_Hlawka330_advB1Span2Cap64p45_6
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 7) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 7 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 7 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,true]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,true]],![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![true,true,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p45_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p45_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p45_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p45_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p45_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p45_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p45_6 p ha hb X h

#print axioms solution
