-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p71
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:05:27.904139+00:00
-- url     : https://prove2.me/submissions/55f353e0-6425-45f4-b679-45bdb785adc1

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
private def cap_Hlawka330_advB1Span2Cap64p71_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p71_0_0_valid : cap_Hlawka330_advB1Span2Cap64p71_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p71_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p71_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p71_0_1_valid : cap_Hlawka330_advB1Span2Cap64p71_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p71_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p71_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(5091907/50000000:ℚ),(568489/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p71_0_2_valid : cap_Hlawka330_advB1Span2Cap64p71_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p71_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p71_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(1125603/20000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p71_0_3_valid : cap_Hlawka330_advB1Span2Cap64p71_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p71_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p71_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p71_0_4_valid : cap_Hlawka330_advB1Span2Cap64p71_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p71_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p71_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p71_0_5_valid : cap_Hlawka330_advB1Span2Cap64p71_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p71_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p71_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p71_0_6_valid : cap_Hlawka330_advB1Span2Cap64p71_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p71_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p71_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p71_0_7_valid : cap_Hlawka330_advB1Span2Cap64p71_0_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p71_0_7) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p71_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p71_0_8_valid : cap_Hlawka330_advB1Span2Cap64p71_0_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p71_0_8) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p71_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p71_0_9_valid : cap_Hlawka330_advB1Span2Cap64p71_0_9.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p71_0_9) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p71_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p71_0_10_valid : cap_Hlawka330_advB1Span2Cap64p71_0_10.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p71_0_10) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p71_0 : ChartReplay 128 42 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 4469004087230087480738622748369666654711593401783385502088420234048999993687933423238578138784286854402861133244890076242501552604015847595564554685879584143597824218845566492884723107905075968635900750932925781017505835534666457452290786479057622080516340530327705480780163378371662185993451976270061840586108473594976502407689833540014701690865362382750487017081662319869956037157461318108669161621343029048228849039953602040622751373950866173873976699062725004118122359315719203082429805265790287585068838606046337123225723566399278502121819033437812302416974867257629557836164437739296308497428062266631941061571946231007281614788295047122597457713704614968199316967333710921353950110345814630606276810093466301680923401851347557068129243531296441369198768819580473461619126578424186896620237846183624439763028155789233768145365796226757591889260043388022152871194869969932353890227313231812692608062830328587498263422130675725294720805676678197737413361177835156463107464407609012665669362575135072561021592234879435167892923398174901557338475729483739381317289144046175578941321386 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p71_0_0,cap_Hlawka330_advB1Span2Cap64p71_0_1,cap_Hlawka330_advB1Span2Cap64p71_0_2,cap_Hlawka330_advB1Span2Cap64p71_0_3,cap_Hlawka330_advB1Span2Cap64p71_0_4,cap_Hlawka330_advB1Span2Cap64p71_0_5,cap_Hlawka330_advB1Span2Cap64p71_0_6,cap_Hlawka330_advB1Span2Cap64p71_0_7,cap_Hlawka330_advB1Span2Cap64p71_0_8,cap_Hlawka330_advB1Span2Cap64p71_0_9,cap_Hlawka330_advB1Span2Cap64p71_0_10]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p71_0_0 : ReplayLeaf 42 11 := (decodeReplayLeaf 16 3733712877084791918732387394010315377932084309253437655706384525702995219843543990168593165380531760551370520005306536136475679471590465029206986619065780181457878362583255661208044505268168953572478801239713205121403614968431874312688077605298304 (-1075091993953224753/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p71_0_1 : ReplayLeaf 42 11 := (decodeReplayLeaf 16 3697888943497213646569723887368241879725557965856094642396496196076549337986420127589078508284320550755009982843444246202232893932166265346166202983794125108856784944612541746581905689505378248467816381718486092864869494030534465113813717139787904 (-212955357233417409/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p71_0_2 : ReplayLeaf 42 11 := (decodeReplayLeaf 16 3683574670029674070788907186140787109610239909179161424249989329165099878959561604906216718211322361902766394530930869299284641447197994002596380400347899599106376818571030950328627392614446731346184628284471942138161567087730903874477167450652800 (-132581890516647489/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p71_0_3 : ReplayLeaf 42 11 := (decodeReplayLeaf 16 3469006066175259597220936303999744535607757144291739285164825672529890288350147217499042657692790046663624708374658883294328879222970291546952171139922397603163557659789400874840898630984458249221733918704014025087087061615803526355181091738693760 (-499435916521811283/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p71_0_4 : ReplayLeaf 42 11 := (decodeReplayLeaf 16 3192448865224998595467637585885031359667521888823451836550923491102015875779957642358642834632356546156040535452463886928400674955422789123501043030559533350484274120869270399935514283552866593295666189804589114178043236964642743137851061036200066 (-287262331974981/78125000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p71_0_5 : ReplayLeaf 42 11 := (decodeReplayLeaf 16 3481703372189756654437746469282373992591927348682589617693589223145248954735658298890233580090656977632100850371106752307941352168031842318803029588499800692128033464486613838641898114209839773865942941648826854980337302448602891045851558660014210 (-250631980932191979/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p71_0_6 : ReplayLeaf 42 11 := (decodeReplayLeaf 16 3690683606916927881676142397531863419775670924013246513218607142992922152007882211638031333027305851046904529952979361020064337491068722546155674028019303278397873823613633813711119447871918279152508119813976651412830560805199720483725944839135360 (-132837757941889029/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p71_0_7 : ReplayLeaf 42 11 := (decodeReplayLeaf 16 3648049234275692468947852875883917176034555257425063582268629223837057206512823167834849647884662066553884126676988786465159591550540284626165675800969807456819092875659919172144318195627861401601621500013514374331513708216228181087507017829224578 (-525212915608949322489/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p71_0_8 : ReplayLeaf 42 11 := (decodeReplayLeaf 16 3661574806661093199484949352188370719483430521452871812217849396738819318594452512246439815502469867930417229389050404961165459164037508668566594854102516525349915052796278052482748213116253251438120255123554713552009731028983170105279222497267974 (-1054320414747713935683/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p71_0 : ChartTree 42 11 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 1 false
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p71_0_0)
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p71_0_1))
                (.leaf leaf_Hlawka330_advB1Span2Cap64p71_0_2))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p71_0_3))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p71_0_4))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p71_0_5))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p71_0_6))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p71_0_7))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p71_0_8)

private theorem support_Hlawka330_advB1Span2Cap64p71_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p71_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p71_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p71_0_0.Valid model_Hlawka330_advB1Span2Cap64p71_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p71_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p71_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p71_0_1.Valid model_Hlawka330_advB1Span2Cap64p71_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p71_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p71_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p71_0_2.Valid model_Hlawka330_advB1Span2Cap64p71_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p71_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p71_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p71_0_3.Valid model_Hlawka330_advB1Span2Cap64p71_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p71_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p71_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p71_0_4.Valid model_Hlawka330_advB1Span2Cap64p71_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p71_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p71_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p71_0_5.Valid model_Hlawka330_advB1Span2Cap64p71_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p71_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p71_0_6_valid : leaf_Hlawka330_advB1Span2Cap64p71_0_6.Valid model_Hlawka330_advB1Span2Cap64p71_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p71_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p71_0_7_valid : leaf_Hlawka330_advB1Span2Cap64p71_0_7.Valid model_Hlawka330_advB1Span2Cap64p71_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p71_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p71_0_8_valid : leaf_Hlawka330_advB1Span2Cap64p71_0_8.Valid model_Hlawka330_advB1Span2Cap64p71_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p71_0_8 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p71_0 : tree_Hlawka330_advB1Span2Cap64p71_0.Valid model_Hlawka330_advB1Span2Cap64p71_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p71_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p71_0_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p71_0_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p71_0_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p71_0_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p71_0_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p71_0_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p71_0_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p71_0_8_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p71_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p71_0.orders model_Hlawka330_advB1Span2Cap64p71_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p71_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p71_0.orders model_Hlawka330_advB1Span2Cap64p71_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p71_0.orders model_Hlawka330_advB1Span2Cap64p71_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p71_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p71_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p71_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p71_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p71_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p71_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p71_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p71_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p71_0_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p71_0_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p71_0_9_valid
    · exact cap_Hlawka330_advB1Span2Cap64p71_0_10_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p71_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p71_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p71_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p71_0.signs i (model_Hlawka330_advB1Span2Cap64p71_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p71_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p71_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p71_0 valid_Hlawka330_advB1Span2Cap64p71_0
private def cap_Hlawka330_advB1Span2Cap64p71_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(354013/6250000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p71_1_1_valid : cap_Hlawka330_advB1Span2Cap64p71_1_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p71_1_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p71_1 : ChartReplay 128 31 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 5552272200675086294743880542344765636618770810867614797457006027234647903038188839553575389423771660499484578634655625881561359599795957437605419101745810816047315678519457145460677499350318590425475825264594423570617320816282842565149181134396726707377283255898744100557538706279538396891965648926697466945249638985177326037739508814825306567580633494663686050927193698434722812792502109597129167337039474996560853788243302355129095047379065533031625362413104865938247487780472566617340967915963437583164056752781682642019272361316083034989913710715339988532495497168499535582222513924738883690046438100348686977744037033583169750699104521761777161923344322610345425136440021216283604708121852669258345437234142754685393973600849067528361963996554184096313216949316834457667050149596769456698730739969 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p71_0_0,cap_Hlawka330_advB1Span2Cap64p71_1_1,cap_Hlawka330_advB1Span2Cap64p71_0_3,cap_Hlawka330_advB1Span2Cap64p71_0_4,cap_Hlawka330_advB1Span2Cap64p71_0_9,cap_Hlawka330_advB1Span2Cap64p71_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p71_1_0 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 3736505342550942882341947050078465364296597384811954625291929487071844626356386551909852618337621653463633425520676908773955663305139175692435424571999017489150930126755251342892424426694824323962780763228209641825589125682130396956443310744805504 (-13448700651007171677/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p71_1_1 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 3666791720499949017277849821815967579890740482906618353550638967906800389081482467016666041636159415321903776074626979799182541076269776605356843888069999331304209405220680185746564933184130819485058140935810529080846383793452047774531412678971520 (-65988911720271849/15625000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p71_1_2 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 3398258667464786391142280494925962939276802458538245408991259697577807551260751962563460949584001905040061555391837020501224061224791115832829472545226140983054557342910126133043671589617549010676028660210001858309941095906663717704536997138047106 (-39140028031611993/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p71_1_3 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 3426964834255373397153538339306913354203104553084521335085339500308206114578660025260882155447234765671554826865370787609644413487581135223046927455441874326195220826445471754472371624986867725971611709253296564174874893395018911785049096647716992 (-39470656378355181/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p71_1_4 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 3140870627521692313053144302812421277375354284651632646849736877112786976434874461671592454549549208977322436769838934002092209685120122154791125925626232806734121342745655747407023041417627981321502615002319957121780301394447102148932316569915522 (-18087758691266781/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p71_1_5 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 3128622995730511491862938879211124997048378742262889806211588195498223323250248482126342365982621413594673354746987773692163856085142090945746101268194174351491948694480935623883178816044283213003758903081804781065932258254158725976449653702811778 (-450430670406021651/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p71_1_6 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 3627965409226241083613238434512316229731268157760375326029072605312195100390857258130488326122137949512640375148014944355957406479293118275793530824108430188822727253202985398864525135649053103501649390126305201958884629184557256714011870667829376 (-261160716569125227/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p71_1_7 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 3579832555417949108996629103882554325218548065044138144392694409162550946654247783203602473133547187206504048252148186886286364352219639220712543704244772012877271175045034562220454014291242708279090066437862729429166502997752386766735436752834688 (-1030783417804802025039/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p71_1 : ChartTree 31 6 :=
  .split 1 true
    (.split 1 false
      (.split 2 true
        (.split 0 true
          (.split 0 false
            (.split 2 false
              (.split 1 true
                (.leaf leaf_Hlawka330_advB1Span2Cap64p71_1_0)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p71_1_1))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p71_1_2))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p71_1_3))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p71_1_4))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p71_1_5))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p71_1_6))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p71_1_7)

private theorem support_Hlawka330_advB1Span2Cap64p71_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p71_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p71_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p71_1_0.Valid model_Hlawka330_advB1Span2Cap64p71_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p71_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p71_1_1_valid : leaf_Hlawka330_advB1Span2Cap64p71_1_1.Valid model_Hlawka330_advB1Span2Cap64p71_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p71_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p71_1_2_valid : leaf_Hlawka330_advB1Span2Cap64p71_1_2.Valid model_Hlawka330_advB1Span2Cap64p71_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p71_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p71_1_3_valid : leaf_Hlawka330_advB1Span2Cap64p71_1_3.Valid model_Hlawka330_advB1Span2Cap64p71_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p71_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p71_1_4_valid : leaf_Hlawka330_advB1Span2Cap64p71_1_4.Valid model_Hlawka330_advB1Span2Cap64p71_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p71_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p71_1_5_valid : leaf_Hlawka330_advB1Span2Cap64p71_1_5.Valid model_Hlawka330_advB1Span2Cap64p71_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p71_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p71_1_6_valid : leaf_Hlawka330_advB1Span2Cap64p71_1_6.Valid model_Hlawka330_advB1Span2Cap64p71_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p71_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p71_1_7_valid : leaf_Hlawka330_advB1Span2Cap64p71_1_7.Valid model_Hlawka330_advB1Span2Cap64p71_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p71_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p71_1_7 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p71_1 : tree_Hlawka330_advB1Span2Cap64p71_1.Valid model_Hlawka330_advB1Span2Cap64p71_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p71_1_0_valid,leaf_Hlawka330_advB1Span2Cap64p71_1_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p71_1_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p71_1_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p71_1_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p71_1_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p71_1_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p71_1_7_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p71_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p71_1.orders model_Hlawka330_advB1Span2Cap64p71_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p71_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p71_1.orders model_Hlawka330_advB1Span2Cap64p71_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p71_1.orders model_Hlawka330_advB1Span2Cap64p71_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p71_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p71_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p71_1_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p71_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p71_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p71_0_9_valid
    · exact cap_Hlawka330_advB1Span2Cap64p71_0_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p71_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p71_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p71_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p71_1.signs i (model_Hlawka330_advB1Span2Cap64p71_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p71_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p71_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p71_1 valid_Hlawka330_advB1Span2Cap64p71_1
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p71_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p71_1 p ha hb X h

#print axioms solution
