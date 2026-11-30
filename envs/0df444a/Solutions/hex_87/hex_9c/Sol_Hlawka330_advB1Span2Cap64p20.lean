-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:41:41.29043+00:00
-- url     : https://prove2.me/submissions/b8b67d49-72ef-49ea-86eb-7bc6e4a9981f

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
private def cap_Hlawka330_advB1Span2Cap64p20_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p20_0_0_valid : cap_Hlawka330_advB1Span2Cap64p20_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p20_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p20_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p20_0_1_valid : cap_Hlawka330_advB1Span2Cap64p20_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p20_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p20_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p20_0_2_valid : cap_Hlawka330_advB1Span2Cap64p20_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p20_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p20_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p20_0_3_valid : cap_Hlawka330_advB1Span2Cap64p20_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p20_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p20_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(330708274253/400000000000:ℚ),(40310071/100000000:ℚ),(214443/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p20_0_4_valid : cap_Hlawka330_advB1Span2Cap64p20_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p20_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p20_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p20_0_5_valid : cap_Hlawka330_advB1Span2Cap64p20_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p20_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p20_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8064516272573/10000000000000:ℚ),(20063241/50000000:ℚ),(9567017/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p20_0_6_valid : cap_Hlawka330_advB1Span2Cap64p20_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p20_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p20_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p20_0_7_valid : cap_Hlawka330_advB1Span2Cap64p20_0_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p20_0_7) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p20_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p20_0_8_valid : cap_Hlawka330_advB1Span2Cap64p20_0_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p20_0_8) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p20_0 : ChartReplay 128 89 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 522157319838248477499546010754271276154601193654192578106614065795212314696336784960384439316231650112565645914013171913099345227567973867928084210121762404638374247072570088799256403528351476274921474421019259951827932659411570010667264757056212260101612241355613739061863987284719552568822219460908210600651944702427071372883676936772859893041424401263703682509229400117937902074584525470936848834455845899286717438182467813349826468270337765094779921370330963473533825216231874049095745837474474501472166373161985103037105525852035274694440311969392067499563089837367660384255080535206862633545298430097414068062366819992399344698966164045142239577846546334067270332793851840215784025382191846649373631942721477382132555337237961001386902581001876129807994568911512935202358408155102449176300924848085694943992542099828925838998608382841747602511257019411965052090366755396505916758129497856614135851608751074183320918892661630901751585430309433905528408304319727149659226265856226913666822399149816114995753036464725911701617354594257188756634948379424150555737289874883546582577523497954435837921762588117145361040744183891046080369402025982597862056922839434173896827172691893358188665521422160785014437702875984897297678802269314573799462428443819076626625910729934116375168740852065759945496287138580564851084270100020215292049615701909850740278845129088509903764763022592132875632552178117770915110527858131818331744311912732925470090474052845627830647328394178242375524638414971716139658556308241066306647743339362031510029977450520317080299044787253674052900697745354078994078944696465625411996830777408890400013030808982894981870664011886719739513375818953041400940059247383994995037851745777350728096297618879753857898403584859089410507195410980712131038596971441489372820365469006234072429341918872920686860719431288267558322719619469903704529555156761956839958138254222177259049293358630214382846196130023770307454369083052763673968552662913572885883688671973005939081490968141888761448094610076518161162407383459216682975072939708561188753890244117916919111320003051591910017989513062190836987771919018319090632058920152589136232779077532500114634386688643426785906683623983561710002368120043898389078514873631655626969042537257132849156976397030885106605321644097427430369323788127867230 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p20_0_0,cap_Hlawka330_advB1Span2Cap64p20_0_1,cap_Hlawka330_advB1Span2Cap64p20_0_2,cap_Hlawka330_advB1Span2Cap64p20_0_3,cap_Hlawka330_advB1Span2Cap64p20_0_4,cap_Hlawka330_advB1Span2Cap64p20_0_5,cap_Hlawka330_advB1Span2Cap64p20_0_6,cap_Hlawka330_advB1Span2Cap64p20_0_7,cap_Hlawka330_advB1Span2Cap64p20_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p20_0_0 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 168046987892841851739622842936982284752317064717659480586154176886462573790965820520632126931593898240516768449021761526458972960024022551618592787579678238759716260384801123574896039657345657688287559816322031377333669111016394416932601682628864 (-1065817483993831832121/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_1 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 2499876900594364047841782386355067154718486141916242784530838047980947117598854153230030847646905266040008402210471337495498864312659378337317747560071092017664947820973793574514056691916321410229260085063134164202860956140291923706303532549800193 (-268752486950878341/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_2 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 2645574031783112219128553199480069885960381820150947216684854527814175681836257980376832334830304216586138706051878012088630577671143231712531766825247770113328330319922888637225695945293766336907132033081826316110523415088680949577144405538210049 (-2133067172124573444183/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_3 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 1277398219686738017012798921844698462338689585139386334197374654336396624365916538306797619522774201789389803873541844285535465502001932297120004035595240290553523745503206545657766419033538760169578461337318398173500862580235288279404689074278657 (-2150332232569753805367/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_4 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 1196955423803132457454915801615739447456126981469633790071522253463651542982336148315045439783456520513384889009942505579449847295059096992544905693524942065137275980083458875025341419827630748193619760489303937293047556402287094737693898480992513 (-2145222661567422640671/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_5 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 2103604095989099944340222063595420618268142379684913362933670372912151968939858940632095155558061928004001048395046470981089644584187016194903698291391366711966671093591178589430757760892848063957840044533433121660120897380070558730653554881970306 (-3335394923201777823/781250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_6 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 98205761925025105318650374072884585082462786841118181736709261185689938039808958769997228766959183913668875838716065222625266370035372940538142400153802460874993456635451105498093367775601009613669338000146421631697826536670958872950090907640068 (-430311371338495873773/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_7 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 290348921599066613092700675134195596320942711035373473600644500857572599367599772871966838747713649381810182954232643530502041663869615093491254611345033224802193433343909097386596504705310096283619406389175577202846164225740603534565886003437830 (-2147588134599478001061/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_8 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 181760983779833824067746817393917592080146949432639622558888887770147255761816464526218365787280949007017445807962577750149880125106991581467098533283246989459994833485888854198264899277583270280229154165428220445190593819592597295852849441419521 (-1071482150944698587103/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_9 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 361678000381082376229868123144655910923350602834748284075282135638415371716693251055216724723035623261368757582077211112912069457493768860141994219538048716436997719273151198794439162422603316457146496182818584765636891718299472052530226958274689 (-26352857840271681441/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_10 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 1277135874993894394522650330518682410954911204394208372103334098579478524419014834266275441446931139576665526897393027635054753302103905926686634051882827990312866131758256569938314353713478887856562444114609041342727392824004582044023451126923523 (-33622137732393069459/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_11 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 1389922265588154668971860975185813188812013478259449233027900460198885512331239906423859036511114281729113502057328372811789200431428769734395463706191835805151708085961737690183772144919318421117600993066597264524963327591097777945827469361893635 (-2130073702392914383893/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_12 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 1097323436822130137623670832559779383719664055875258507148702798133661517479959122875023690694501568583743315913584344405132824474306194969546442349111211587814742296314551102843134489994860297565754892725424061483546997551857936503896430598500611 (-67033317468167901123/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_13 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 1537313671522276952011159932684590801054756020686973551881506953315078413317086241322117705288533218148301372467771494055050055375186767825853521676069592784576591781747995028930261330695768466837193456652163149980401986107471255591154761447063681 (-255847354655236146873/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_14 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 964011387081446098144486977260127023199207942120536216732584011317750328569481734931798397100414189903060044484466715070053299000251973594889270256737234115153585352871359157144873935776898040667672856598406554383540196849906383117602153831559297 (-1072126399104893614647/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_15 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 1937338718921123387158719932514413214596114947326559741280833795237093353667084886097262732607007280126505344229788041960376361900341305367210097674272711200522660186165465040805723538632368932768121269861952208153244767541515420695905483136499842 (-1075322898696257548899/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_16 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 776083402312376939264484913786765217184705524878817140044236075527543099273799150256940706232464332424238830542242364109178549772885525163428779680195031414236137559316607669167279872738518756307297362195554749362405413462015810658483620970172546 (-527199265122488672487/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_17 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 687755549127233532302162831849014946351417704088995396035510465750448826242672111365633022941353497065708681247255130085614381017398075258018677439442218725086342936777730780277481073045150529701448259130489351225926936997632199767704551611920514 (-106784515393836956409/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_0_18 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 1091546748381020844065059593238924357051897615647663980806839471203852596554290761289540220059781953239299236647078139504979995278828868184178604979531242020106745835349803888727641716919262093080890355088418364566434223717742186098415873930166536 (-1072054091800601837769/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p20_0 : ChartTree 89 9 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_0)
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_1)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_2))
            (.split 2 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_3)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_4))))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_5)
          (.split 2 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_6)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_7))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_8))))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_9)
          (.split 2 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_10)
            (.split 2 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_11)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_12))))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_13)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_14))))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_15)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_16)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_17)))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p20_0_18))

private theorem support_Hlawka330_advB1Span2Cap64p20_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p20_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_0.Valid model_Hlawka330_advB1Span2Cap64p20_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p20_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_1.Valid model_Hlawka330_advB1Span2Cap64p20_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p20_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_2.Valid model_Hlawka330_advB1Span2Cap64p20_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p20_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_3.Valid model_Hlawka330_advB1Span2Cap64p20_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p20_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_4.Valid model_Hlawka330_advB1Span2Cap64p20_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p20_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_5.Valid model_Hlawka330_advB1Span2Cap64p20_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p20_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_6_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_6.Valid model_Hlawka330_advB1Span2Cap64p20_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p20_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_7_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_7.Valid model_Hlawka330_advB1Span2Cap64p20_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p20_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_8_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_8.Valid model_Hlawka330_advB1Span2Cap64p20_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p20_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_9_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_9.Valid model_Hlawka330_advB1Span2Cap64p20_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p20_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_10_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_10.Valid model_Hlawka330_advB1Span2Cap64p20_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p20_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_11_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_11.Valid model_Hlawka330_advB1Span2Cap64p20_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p20_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_12_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_12.Valid model_Hlawka330_advB1Span2Cap64p20_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p20_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_13_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_13.Valid model_Hlawka330_advB1Span2Cap64p20_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p20_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_14_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_14.Valid model_Hlawka330_advB1Span2Cap64p20_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p20_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_15_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_15.Valid model_Hlawka330_advB1Span2Cap64p20_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p20_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_16_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_16.Valid model_Hlawka330_advB1Span2Cap64p20_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p20_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_17_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_17.Valid model_Hlawka330_advB1Span2Cap64p20_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p20_0_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_0_18_valid : leaf_Hlawka330_advB1Span2Cap64p20_0_18.Valid model_Hlawka330_advB1Span2Cap64p20_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p20_0_18 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p20_0 : tree_Hlawka330_advB1Span2Cap64p20_0.Valid model_Hlawka330_advB1Span2Cap64p20_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p20_0_0_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p20_0_1_valid,leaf_Hlawka330_advB1Span2Cap64p20_0_2_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p20_0_3_valid,leaf_Hlawka330_advB1Span2Cap64p20_0_4_valid⟩⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p20_0_5_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p20_0_6_valid,leaf_Hlawka330_advB1Span2Cap64p20_0_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p20_0_8_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p20_0_9_valid,⟨leaf_Hlawka330_advB1Span2Cap64p20_0_10_valid,⟨leaf_Hlawka330_advB1Span2Cap64p20_0_11_valid,leaf_Hlawka330_advB1Span2Cap64p20_0_12_valid⟩⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p20_0_13_valid,leaf_Hlawka330_advB1Span2Cap64p20_0_14_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p20_0_15_valid,⟨leaf_Hlawka330_advB1Span2Cap64p20_0_16_valid,leaf_Hlawka330_advB1Span2Cap64p20_0_17_valid⟩⟩,leaf_Hlawka330_advB1Span2Cap64p20_0_18_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p20_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p20_0.orders model_Hlawka330_advB1Span2Cap64p20_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p20_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p20_0.orders model_Hlawka330_advB1Span2Cap64p20_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p20_0.orders model_Hlawka330_advB1Span2Cap64p20_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p20_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_8_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p20_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p20_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p20_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p20_0.signs i (model_Hlawka330_advB1Span2Cap64p20_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p20_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p20_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p20_0 valid_Hlawka330_advB1Span2Cap64p20_0
private def cap_Hlawka330_advB1Span2Cap64p20_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p20_1_1_valid : cap_Hlawka330_advB1Span2Cap64p20_1_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p20_1_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p20_1_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p20_1_6_valid : cap_Hlawka330_advB1Span2Cap64p20_1_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p20_1_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p20_1 : ChartReplay 128 47 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 12961139742247652639591669752494175450921276206374826006813597988552748161604937936669160181204721354418203140918192020452834661519956932460591755398551501985847040910593962725150124363965468446871682138235938549734556828323505927683040435242028365963745293352926005198026623259665843480592414857377629185351230588591353743567523114217509827630037175370108804653512559673808325672637631264777877071225555757970212901038169510309587088542731343429836179994694307309126949399861049348966823157699745820422587830872182886903911846917013056412275963000851605489688120183690100455625263700543239185541527285957714790503972617316937003974492159816400404531414883851620637910053241379180167284758386976997384774501516556273497021796521337853378238961976498539077369016217212460962095975095880137010811958279044425281918644357294201709747547912046919231877399652790556291118055453755314721797257199722749175747600062505077948791532905377283325086205335826110343233717774231726492289338698197303418651014437185667052034785377050015542613145219170514445421914846669402630829196690862068155372003697755305266127975005441445637041011339754835245170332383819466477371175623866233789229206280552090302521231878744485281705040857079 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p20_0_0,cap_Hlawka330_advB1Span2Cap64p20_1_1,cap_Hlawka330_advB1Span2Cap64p20_0_1,cap_Hlawka330_advB1Span2Cap64p20_0_4,cap_Hlawka330_advB1Span2Cap64p20_0_6,cap_Hlawka330_advB1Span2Cap64p20_0_2,cap_Hlawka330_advB1Span2Cap64p20_1_6,cap_Hlawka330_advB1Span2Cap64p20_0_3,cap_Hlawka330_advB1Span2Cap64p20_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p20_1_0 : ReplayLeaf 47 9 := (decodeReplayLeaf 15 141305915884804818172414386843522934490873784956544704070046807851150150075879838327258204410175426815879579784463585492692792228399435863614230559968305665037504383087619316393905872262219454734402841636085054076658838380278837504 (-2120915350527070800549/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_1_1 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 2490849190460185795712769537104845903703591932268672286618481948039354696064792394461040092606038914492803324362742057945544976505143345853717863958509752537351031874077114536862569759933852038890660997182508993694720598016890098297454404942614658 (-266602660659911379/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_1_2 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3410682246277428192663089463200572703156162987549749428027715703945033572787972420343737325688973423320479386732936941582265495377850422274383323924900552622799569490558617155007140219023526600827746366703237880573371753694680844498223745177485568 (-528349462215511101/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_1_3 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 98205761925025135059585721323795716106684680644661454703359887945584012651729742422039021665694154075455060153877772270820131156284386660866998352809087000100170144328105317631457489107405699713871869632994303171610466483181192505582715149082883 (-43039458683101980729/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_1_4 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3135487351932122911472935840683897897371821570308390025753095971025157391288603704280446189469877144383684792112696026863880437128679699166129229430682309960621645826415181658851843061945030935838730595199646911732061713553111340799595342624973060 (-8567763312593727/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_1_5 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 1975859682018282990510754571892727778101885307623737671017993570323521237626957743908261741831329252512244305464768228005039443974501431490794568387503829139077212426129551703685386357704704114738779443946485487556078715872281685164971411636367490 (-209724977886138104409/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_1_6 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 2367276218596556795920465991405640139576215600175886412174059414003391295319147402635897601765434092749051080606987492057807009042912376144702243970798151153147919710656206519986626716216538676592060708695363254402728407461554581879580859240177794 (-1063224177227302486491/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_1_7 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 477872371476897403149669549162582741940444745142778815301673096183234809037460265544339072850216358698041232640217763076389918199492982351950753110940795401900791005363992560698727734779156764989878285859359984267087947823614218512781634035560578 (-1065210988696393331961/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_1_8 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3603643618206860668846796858302680868701559211481783672656168453508307910356985558022638696515616675064089563510221443081682466790731714002873438893826658654864291100580948403302660176666104273453285659020970003579153649986039793134483361717432449 (-1037639613974286921/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_1_9 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 815916167014547422720849778798380563280740678807344731400321320223394307032348819936524522567413271047832769828791901386416244902678110118518458972282180622663852765186084596136624672437392046811837269340913034677226746268377148097641776545476738 (-211948760674893248019/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_1_10 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 837652070780539070247467939352048560111720976483241927413988415164224006790761574055955399095414418130343092212907406355015042220417789856673881352342451402685892489107557169123817342509959913261481654570307400240163703318388888566513238637736200 (-16645847616579665313/3906250000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p20_1 : ChartTree 47 9 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p20_1_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p20_1_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p20_1_2)
          (.split 0 true
            (.leaf leaf_Hlawka330_advB1Span2Cap64p20_1_3)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p20_1_4))))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p20_1_5)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p20_1_6)))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p20_1_7)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p20_1_8)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p20_1_9)))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p20_1_10))

private theorem support_Hlawka330_advB1Span2Cap64p20_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p20_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p20_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p20_1_0.Valid model_Hlawka330_advB1Span2Cap64p20_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p20_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_1_1_valid : leaf_Hlawka330_advB1Span2Cap64p20_1_1.Valid model_Hlawka330_advB1Span2Cap64p20_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p20_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_1_2_valid : leaf_Hlawka330_advB1Span2Cap64p20_1_2.Valid model_Hlawka330_advB1Span2Cap64p20_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p20_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_1_3_valid : leaf_Hlawka330_advB1Span2Cap64p20_1_3.Valid model_Hlawka330_advB1Span2Cap64p20_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p20_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_1_4_valid : leaf_Hlawka330_advB1Span2Cap64p20_1_4.Valid model_Hlawka330_advB1Span2Cap64p20_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p20_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_1_5_valid : leaf_Hlawka330_advB1Span2Cap64p20_1_5.Valid model_Hlawka330_advB1Span2Cap64p20_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p20_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_1_6_valid : leaf_Hlawka330_advB1Span2Cap64p20_1_6.Valid model_Hlawka330_advB1Span2Cap64p20_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p20_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_1_7_valid : leaf_Hlawka330_advB1Span2Cap64p20_1_7.Valid model_Hlawka330_advB1Span2Cap64p20_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p20_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_1_8_valid : leaf_Hlawka330_advB1Span2Cap64p20_1_8.Valid model_Hlawka330_advB1Span2Cap64p20_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p20_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_1_9_valid : leaf_Hlawka330_advB1Span2Cap64p20_1_9.Valid model_Hlawka330_advB1Span2Cap64p20_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p20_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_1_10_valid : leaf_Hlawka330_advB1Span2Cap64p20_1_10.Valid model_Hlawka330_advB1Span2Cap64p20_1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p20_1_10 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p20_1 : tree_Hlawka330_advB1Span2Cap64p20_1.Valid model_Hlawka330_advB1Span2Cap64p20_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p20_1_0_valid,leaf_Hlawka330_advB1Span2Cap64p20_1_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p20_1_2_valid,⟨leaf_Hlawka330_advB1Span2Cap64p20_1_3_valid,leaf_Hlawka330_advB1Span2Cap64p20_1_4_valid⟩⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p20_1_5_valid,leaf_Hlawka330_advB1Span2Cap64p20_1_6_valid⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p20_1_7_valid,⟨leaf_Hlawka330_advB1Span2Cap64p20_1_8_valid,leaf_Hlawka330_advB1Span2Cap64p20_1_9_valid⟩⟩,leaf_Hlawka330_advB1Span2Cap64p20_1_10_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p20_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p20_1.orders model_Hlawka330_advB1Span2Cap64p20_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p20_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p20_1.orders model_Hlawka330_advB1Span2Cap64p20_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p20_1.orders model_Hlawka330_advB1Span2Cap64p20_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p20_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_1_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_1_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_8_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p20_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p20_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p20_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p20_1.signs i (model_Hlawka330_advB1Span2Cap64p20_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p20_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p20_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p20_1 valid_Hlawka330_advB1Span2Cap64p20_1
private def model_Hlawka330_advB1Span2Cap64p20_2 : ChartReplay 128 24 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 931631550980883561954621805056323036081043101721860258876647335899613752327061718334496100644065096497019997221999889316431704189631167969855726559649099070707082227211368111006990512877977986872047282272930286433758455366878718981276451456762703947762398897109058338229198488313896452369647740439593379127104749616118042498606405745036058414187655289901647867967041508922482650707760079862926669393439964831725170599615504675444176169418484437467078596887185608103118512590068762076518384797327305971191461246694598163492071843825431511627972012681797052899474122486021073706320990206877169137648772296889690457234897661 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p20_0_5,cap_Hlawka330_advB1Span2Cap64p20_0_7,cap_Hlawka330_advB1Span2Cap64p20_0_1,cap_Hlawka330_advB1Span2Cap64p20_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p20_2_0 : ReplayLeaf 24 4 := (decodeReplayLeaf 16 284357736678055127012743982940757881696518050098933043928606661775239612683855594729660216297076273815831254374633305788230539966286020143809678958594545283510106723621824581268064826325480079950538204429985354900545467608760940464350165279281281 (-263167788318106779/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_2_1 : ReplayLeaf 24 4 := (decodeReplayLeaf 16 351467264670627217458398817393110194629270502527409859924441680527549398638032451062746920507827301347397719302328869451584924449737221664509619664619704167840290023906332916957894924330805923857290658610956855963227262551356863018548432247406721 (-105338035161023010027/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_2_2 : ReplayLeaf 24 4 := (decodeReplayLeaf 16 1409084341829985989202596746599791470134670500595577232045002214264506933889484475624321519535080878908206650849630719214186463228834089274359242784542373459863348555403096234007417534335722461427107333113923165762484566387365014273587127384318465 (-1053315415437114601491/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_2_3 : ReplayLeaf 24 4 := (decodeReplayLeaf 16 1033391738645452985885751567628237785071029859216706927193746570462631874272913280484693983964438826106933131368040575463348752080812094798022558810949641388925322738427204459094570282619789422038590396483112819718637416119692914782668033313858049 (-1068511583044376957511/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p20_2 : ChartTree 24 4 :=
  .split 1 false
    (.leaf leaf_Hlawka330_advB1Span2Cap64p20_2_0)
    (.split 2 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p20_2_1)
      (.split 2 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p20_2_2)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p20_2_3)))

private theorem support_Hlawka330_advB1Span2Cap64p20_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p20_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p20_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p20_2_0.Valid model_Hlawka330_advB1Span2Cap64p20_2 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p20_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_2_1_valid : leaf_Hlawka330_advB1Span2Cap64p20_2_1.Valid model_Hlawka330_advB1Span2Cap64p20_2 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p20_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_2_2_valid : leaf_Hlawka330_advB1Span2Cap64p20_2_2.Valid model_Hlawka330_advB1Span2Cap64p20_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p20_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_2_3_valid : leaf_Hlawka330_advB1Span2Cap64p20_2_3.Valid model_Hlawka330_advB1Span2Cap64p20_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p20_2_3 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p20_2 : tree_Hlawka330_advB1Span2Cap64p20_2.Valid model_Hlawka330_advB1Span2Cap64p20_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB1Span2Cap64p20_2_0_valid,⟨leaf_Hlawka330_advB1Span2Cap64p20_2_1_valid,⟨leaf_Hlawka330_advB1Span2Cap64p20_2_2_valid,leaf_Hlawka330_advB1Span2Cap64p20_2_3_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p20_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p20_2.orders model_Hlawka330_advB1Span2Cap64p20_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p20_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p20_2.orders model_Hlawka330_advB1Span2Cap64p20_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p20_2.orders model_Hlawka330_advB1Span2Cap64p20_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p20_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_3_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p20_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p20_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p20_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p20_2.signs i (model_Hlawka330_advB1Span2Cap64p20_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p20_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p20_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p20_2 valid_Hlawka330_advB1Span2Cap64p20_2
private def model_Hlawka330_advB1Span2Cap64p20_3 : ChartReplay 128 13 2 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1024285619028097760558053655271273984757454865784203299554511446557842759433006123927341353886621830835263104636080488051567523588130638390981465935264697088736317164542101264405844007071058947536830226262065158450365057557316892606912437112268709898334766640864249539905580809216945119080486979206101930506109925087954018167082094820009 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p20_0_5,cap_Hlawka330_advB1Span2Cap64p20_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p20_3_0 : ReplayLeaf 13 2 := (decodeReplayLeaf 16 288976612972462087317513924758553349743742437164426541063470914489863368477760899016536270032908367836456051015840302742062934725407465779024563476588455609091632762863385580260347531024171138611901610156605627583198233616085547365232063545643137 (-26236208128826048001/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p20_3_1 : ReplayLeaf 13 2 := (decodeReplayLeaf 16 959835985840688183943279541226702407264316476743054995712011422017726260740431407118246180975404510937092786163541437653231204574347078816020909092025859813775364785132883921891783390876586575739470249476058858880379969773235829993666859290472577 (-1075991539744720963023/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p20_3 : ChartTree 13 2 :=
  .split 2 false
    (.leaf leaf_Hlawka330_advB1Span2Cap64p20_3_0)
    (.leaf leaf_Hlawka330_advB1Span2Cap64p20_3_1)

private theorem support_Hlawka330_advB1Span2Cap64p20_3 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p20_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p20_3_0_valid : leaf_Hlawka330_advB1Span2Cap64p20_3_0.Valid model_Hlawka330_advB1Span2Cap64p20_3 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_3) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p20_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p20_3_1_valid : leaf_Hlawka330_advB1Span2Cap64p20_3_1.Valid model_Hlawka330_advB1Span2Cap64p20_3 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_3) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p20_3_1 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p20_3 : tree_Hlawka330_advB1Span2Cap64p20_3.Valid model_Hlawka330_advB1Span2Cap64p20_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB1Span2Cap64p20_3_0_valid,leaf_Hlawka330_advB1Span2Cap64p20_3_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p20_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p20_3.orders model_Hlawka330_advB1Span2Cap64p20_3.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p20_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p20_3.orders model_Hlawka330_advB1Span2Cap64p20_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p20_3.orders model_Hlawka330_advB1Span2Cap64p20_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p20_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p20_0_7_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p20_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p20_3.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p20_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p20_3.signs i (model_Hlawka330_advB1Span2Cap64p20_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p20_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p20_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p20_3 valid_Hlawka330_advB1Span2Cap64p20_3

private def model_Hlawka330_advB1Span2Cap64p20_4 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 24069515887118965676391563348263353191139037064405581188832839932748851563576835054430200486685047798795 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p20_4_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 1180866208243740557422782789723199546305156609757875435348072597283864998717435274873405957544683699334558212853073755492352909116241218560509019356502312865176437884215742043825417218545764411855490324261965018703700339191895964470351978776240128 (-21418380180510921/5000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p20_4 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p20_4_0

private theorem support_Hlawka330_advB1Span2Cap64p20_4 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p20_4.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p20_4_0_valid : leaf_Hlawka330_advB1Span2Cap64p20_4_0.Valid model_Hlawka330_advB1Span2Cap64p20_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p20_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p20_4 : tree_Hlawka330_advB1Span2Cap64p20_4.Valid model_Hlawka330_advB1Span2Cap64p20_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p20_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p20_4 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p20_4.orders model_Hlawka330_advB1Span2Cap64p20_4.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p20_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p20_4.orders model_Hlawka330_advB1Span2Cap64p20_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p20_4.orders model_Hlawka330_advB1Span2Cap64p20_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p20_4.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p20_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p20_4.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p20_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p20_4.signs i (model_Hlawka330_advB1Span2Cap64p20_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p20_4 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p20_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p20_4 valid_Hlawka330_advB1Span2Cap64p20_4

private def model_Hlawka330_advB1Span2Cap64p20_5 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p20_5_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2084913078501247933431508781414847769070604005495514085861767462387799812253822812411829347955958666528117582795254195274265251638449094541258100885340509225185009454806107831092699230007548418154878688843610616729505042731023598859111319313055744 (-739907531636543079/195312500000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p20_5 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p20_5_0

private theorem support_Hlawka330_advB1Span2Cap64p20_5 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p20_5.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p20_5_0_valid : leaf_Hlawka330_advB1Span2Cap64p20_5_0.Valid model_Hlawka330_advB1Span2Cap64p20_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p20_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p20_5 : tree_Hlawka330_advB1Span2Cap64p20_5.Valid model_Hlawka330_advB1Span2Cap64p20_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p20_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p20_5 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p20_5.orders model_Hlawka330_advB1Span2Cap64p20_5.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p20_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p20_5.orders model_Hlawka330_advB1Span2Cap64p20_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p20_5.orders model_Hlawka330_advB1Span2Cap64p20_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p20_5.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p20_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p20_5.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p20_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p20_5.signs i (model_Hlawka330_advB1Span2Cap64p20_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p20_5 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p20_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p20_5 valid_Hlawka330_advB1Span2Cap64p20_5

private def model_Hlawka330_advB1Span2Cap64p20_6 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p20_6_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 1775067690873893583497592544126395193457996151103715231379130364477249171073680738079405288078727485815697079151049685188025502267402315555798876753097889359251462299886895842557475898803995296005572179723051961600430648865807688629668446475812864 (-939436115934510935781/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p20_6 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p20_6_0

private theorem support_Hlawka330_advB1Span2Cap64p20_6 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p20_6.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p20_6_0_valid : leaf_Hlawka330_advB1Span2Cap64p20_6_0.Valid model_Hlawka330_advB1Span2Cap64p20_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p20_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p20_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p20_6 : tree_Hlawka330_advB1Span2Cap64p20_6.Valid model_Hlawka330_advB1Span2Cap64p20_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p20_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p20_6 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p20_6.orders model_Hlawka330_advB1Span2Cap64p20_6.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p20_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p20_6.orders model_Hlawka330_advB1Span2Cap64p20_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p20_6.orders model_Hlawka330_advB1Span2Cap64p20_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p20_6.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p20_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p20_6.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p20_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p20_6.signs i (model_Hlawka330_advB1Span2Cap64p20_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p20_6 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p20_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p20_6 valid_Hlawka330_advB1Span2Cap64p20_6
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
    let O : Fin 7 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]]]
    let S : Fin 7 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p20_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p20_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p20_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p20_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p20_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p20_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p20_6 p ha hb X h

#print axioms solution
