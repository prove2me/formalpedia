-- Prove2me | solution 1 for Hlawka320.advB1Span3p38
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:34:57.17643+00:00
-- url     : https://prove2.me/submissions/ff1fffd6-0b47-4230-a4e2-71474b738a28

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B1Span3N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112282486246, 10112282486249), (10224944051702, 10224944051705), (10337983045403, 10337983045406),
  (10451397836146, 10451397836149), (10565186812104, 10565186812107), (10679348380448, 10679348380451), (10793880966988, 10793880966991),
  (10908783015813, 10908783015816), (11024052988949, 11024052988952), (11139689366022, 11139689366025), (11255690643930, 11255690643933),
  (11372055336523, 11372055336526), (11488781974294, 11488781974297), (11605869104072, 11605869104075), (11723315288732, 11723315288735),
  (11841119106900, 11841119106903), (11959279152679, 11959279152682), (12077794035368, 12077794035371), (12196662379201, 12196662379204),
  (12315882823080, 12315882823083), (12435454020324, 12435454020327), (12555374638421, 12555374638424), (12675643358783, 12675643358786),
  (12796258876510, 12796258876513), (12917219900159, 12917219900162), (13038525151517, 13038525151520), (13160173365382, 13160173365385),
  (13282163289347, 13282163289350), (13404493683587, 13404493683590), (13527163320656, 13527163320659), (13650170985285, 13650170985288),
  (13773515474183, 13773515474186), (13897195595850, 13897195595853), (14021210170382, 14021210170385), (14145558029292, 14145558029295),
  (14270238015330, 14270238015333), (14395248982302, 14395248982305), (14520589794906, 14520589794909), (14646259328557, 14646259328560),
  (14772256469223, 14772256469226), (14898580113266, 14898580113269), (15025229167283, 15025229167286), (15152202547951, 15152202547954),
  (15279499181876, 15279499181879), (15407118005444, 15407118005447), (15535057964677, 15535057964680), (15663318015089, 15663318015092),
  (15791897121550, 15791897121553), (15920794258144, 15920794258147), (16050008408042, 16050008408045), (16179538563364, 16179538563367),
  (16309383725056, 16309383725059), (16439542902763, 16439542902766), (16570015114702, 16570015114705), (16700799387546, 16700799387549),
  (16831894756301, 16831894756304), (16963300264194, 16963300264197), (17095014962554, 17095014962557), (17227037910705, 17227037910708),
  (17359368175852, 17359368175855), (17492004832977, 17492004832980), (17624946964729, 17624946964732), (17758193661326, 17758193661329),
  (17891744020448, 17891744020451), (18025597147140, 18025597147143), (18159752153712, 18159752153715), (18294208159647, 18294208159650),
  (18428964291502, 18428964291505), (18564019682816, 18564019682819), (18699373474021, 18699373474024), (18835024812353, 18835024812356),
  (18970972851759, 18970972851762), (19107216752819, 19107216752822), (19243755682654, 19243755682657), (19380588814845, 19380588814848),
  (19517715329356, 19517715329359), (19655134412445, 19655134412448), (19792845256592, 19792845256595), (19930847060420, 19930847060423),
  (20069139028616, 20069139028619), (20207720371859, 20207720371862), (20346590306747, 20346590306750), (20485748055720, 20485748055723),
  (20625192846995, 20625192846998), (20764923914491, 20764923914494), (20904940497764, 20904940497767), (21045241841936, 21045241841939),
  (21185827197632, 21185827197635), (21326695820911, 21326695820914), (21467846973205, 21467846973208), (21609279921253, 21609279921256),
  (21750993937041, 21750993937044), (21892988297738, 21892988297741), (22035262285640, 22035262285643), (22177815188106, 22177815188109),
  (22320646297504, 22320646297507), (22463754911148, 22463754911151), (22607140331250, 22607140331253), (22750801864855, 22750801864858),
  (22894738823793, 22894738823796), (23038950524622, 23038950524625), (23183436288577, 23183436288580), (23328195441514, 23328195441517),
  (23473227313865, 23473227313868), (23618531240579, 23618531240582), (23764106561082, 23764106561085), (23909952619218, 23909952619221),
  (24056068763208, 24056068763211), (24202454345600, 24202454345603), (24349108723220, 24349108723223), (24496031257131, 24496031257134),
  (24643221312580, 24643221312583), (24790678258960, 24790678258963), (24938401469765, 24938401469768), (25086390322541, 25086390322544),
  (25234644198849, 25234644198852), (25383162484221, 25383162484224), (25531944568117, 25531944568120), (25680989843888, 25680989843891),
  (25830297708728, 25830297708731), (25979867563643, 25979867563646), (26129698813405, 26129698813408), (26279790866518, 26279790866521),
  (26430143135177, 26430143135180), (26580755035230, 26580755035233), (26731625986143, 26731625986146), (26882755410962, 26882755410965),
  (27034142736279, 27034142736282)
]

def supportGridAdverse375BLower320B1Span3N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower320B1Span3N128[i.val]!⟩

theorem supportGridValidAdverse375BLower320B1Span3N128 : supportGridAdverse375BLower320B1Span3N128.Valid (33/23:ℚ) (33/23:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (13/4 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (475452570611/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (51394582311/312500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2475452570611/2000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2475452570611/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(13/4:ℚ)) ⟨2475452570611, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14021889487007/10000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14021889487007/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(13/4:ℚ)) ⟨14021889487007, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (13/4 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118099/100000:ℚ),(113283/50000:ℚ),(71317/100000:ℚ),(475452570611/2000000000000:ℚ),(51394582311/312500000000:ℚ)⟩
private def cap_adv320B1Span3p38_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p38_0_0_valid : cap_adv320B1Span3p38_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p38_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p38_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p38_0_1_valid : cap_adv320B1Span3p38_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p38_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p38_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p38_0_2_valid : cap_adv320B1Span3p38_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p38_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p38_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p38_0_3_valid : cap_adv320B1Span3p38_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p38_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p38_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p38_0_4_valid : cap_adv320B1Span3p38_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p38_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p38_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(39517/3125000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p38_0_5_valid : cap_adv320B1Span3p38_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p38_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p38_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8028827120301/10000000000000:ℚ),(8217367/20000000:ℚ),(2607507/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p38_0_6_valid : cap_adv320B1Span3p38_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p38_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p38_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1758297070713/2000000000000:ℚ),(7604103/25000000:ℚ),(39517/3125000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p38_0_7_valid : cap_adv320B1Span3p38_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p38_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p38_0_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7159076458453/10000000000000:ℚ),(6522733/12500000:ℚ),(1078253/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p38_0_8_valid : cap_adv320B1Span3p38_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p38_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p38_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p38_0_9_valid : cap_adv320B1Span3p38_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p38_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p38_0 : ChartReplay 128 81 10 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 96316379310818616546917873912539595808221209280560726878718821893932840583958884202871408942879807626355257949887966249563455661466534842027943950413208473600689898377348041123308256125869149912451328290630731684522660519634213120794064464618178656526677157649083934811357074076797858508865961485999204562031666333130603454142724353956624380889730164328815758699500208683391498982269794384443417070865668210772369962671644625370371306567060772193849744331758350962830352651585994117413179523970342365252890668009406611332112953223462777172328640889664852607965788393873072771451422021387647455070051318365048437653792212153222920829926630284850976383972650974257014828806321572666349150568231214656191740291144502509393111111096576973521530706856575452246145169866790498078718087753278011354970646064331699345476191165060381325199100344692636387250858687381329953615328278086582791628698140435020444236162578168690221573843087472532518777303899842143220527963293399781025736454568716027829594456936646659357923058434446178425810648338379114307096994959446281144836993001153228524411977434934097140110716099320896823194163158327734948674679912310543550123833623440057485049680249566829913476197169811880490856189681551550972083760136982770415622826568249519795584876224635110530225860548299158082784477898065551691958845277138656920696703551444951422654725185117296130108333276468627079300818866250574711937553414417135467186496195054355537062815721366393394883203734401040021475088394616877852868290160121858596396190577224757061258382846919742675366476318389392845998786566376342917493859561391316340561711824428377615624680566012849093746635082141394121796609340955105481442011535898334011970772946016954020643216703431114939684307059684018475519488988994997745220302120729430146028324572620126137705948273152406532549581274164816904594363138923263942038592292280058372082989005082490925027307632667372418333673246758491698417753015639228068284847486921240242858597116935306702354402810015291577373456604297362856455130702131708260470342262721657689225150208601187884655539881098054520272847389 j.val
  caps := ![cap_adv320B1Span3p38_0_0,cap_adv320B1Span3p38_0_1,cap_adv320B1Span3p38_0_2,cap_adv320B1Span3p38_0_3,cap_adv320B1Span3p38_0_4,cap_adv320B1Span3p38_0_5,cap_adv320B1Span3p38_0_6,cap_adv320B1Span3p38_0_7,cap_adv320B1Span3p38_0_8,cap_adv320B1Span3p38_0_9]
  extra := asRow 0 0

private def leaf_adv320B1Span3p38_0_0 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 2394795140207983200306858706239769661463927468398476572001107988255599815877186323939243321612928104630500443328309396133796560497159768910633174796924687890659844753233115213995111346529069415055505821259801616450089605482101005796302740177387649 (-2030574600875116553241/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_1 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 1808895283452902931459476577277462298628296528973202011421200436200007635307275240741055512859871707225442256614136587136319097415924624245157152581666525789048974921655538945314559587517855086856601127995706798898648463502287300571057715572228354 (-401585933819399687397/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_2 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 1840873648091768885250817094360656950934552846030619268744547185644382073684637203386011576736639488613325896127120518621853530787497119663564997922344416616695499004881048821463525643100788824435516489076301416455030572036444833642772620578943236 (-406796350101386945913/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_3 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 1742200578889464033088401377113696545631368016448185797269737739749749183132662439149871216738430023517053895201399545869600024389607546642012946516179340781240809186361725812709568662643266840280207825818596064984290311371735407726512393594097797 (-504477465663695406087/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_4 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 1654235663646147536661224516388924291998039009278759547770674781877845249305253389957810977829554891981671974720861738538727058533356760625419920049097852505788591372432187828725036844257416834569904626872249888281582304915618104764194913122807937 (-2022232470917169405327/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_5 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 1111372005542678225633425773825517885824986180838338592270359794641949020473219176043450009439181908007133010068559903434345297408991607535712658381932551932705975680255230128941954315128294634373253487881522052393633933664647404077080731613786370 (-1012389689550765015657/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_6 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 1535199494196151208923114265977560636492185598392260005146303710011048623001875455323036091164492115611253370297603197534670920831932940545251264328132488513617160509119618220263737067908458056970541723701818651011257519311774463169277065894514948 (-2042415496027486816029/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_7 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 1300353849155319403240327283449438191366219063644805285633720643937026046711284693112946703107872639069860172875414796890862819841838022217002306692540311466445935841739763722086777261761841379960580012491556715810526146032487625293243318382473345 (-2010692887976639322771/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_8 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 910470096347872146260492395959205604086510450314733390545942779774032961150100385626073813580418091366025547581020982447788009006475622804694454500934348334492390380023091101999906366590276219460304333874340620633341941210155572975710680298275074 (-408592516191483201507/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_9 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 3468899065381156608025761913181373484106838543293078789573660029919466655999860905720333341210336992376863677631771195562843166168118197777745322739618047016568170249583768683106123201052020910220495590547560064225903763466787660432735389493244035 (-124855132520532693/31250000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_10 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 1421239533061704629057371670069136297705821198434166308595998425825938813595706623746616969654578703416941201627148046125975472432791770005940547801381143307934080207981782473032428490964657450118592471118461362116398020316359103062636469750169860 (-2030874579060311900343/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_11 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 419682120243175862837454924113405543614626412445670539373031349904517579419452101797009351866119902153839798746035216140128831737110900700784698056624903295017699834808691558071085866174841414587453422997742942382211833073369427246125139703087233 (-1009427638127318503383/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_12 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 1054550442412098752494527979192408164903556140444030234233878145821716372998619366990015191611201497211496630424224807624205754171823815615820539249599594862783985896962437031977711468911592321920694477141228330968441691913995963277098244442431748 (-203784543609905060949/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_13 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 959414416256328765464056951364475169713009492845703723606848422473751472747665342799276041533296128538303239400148983248425475040437662721704282897695408768310934341962546377550466056745975651569501188710364254284930549054088366163218677993656580 (-254700843798148794273/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_14 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 1644916175786668461990390618778207930084578016287688731008149859548929132314369452921880523794469681154834095516517798538047481273705023076869320360330379464366664970648951469150281560071096959747247829233648862707365913082573100278622293950472708 (-204295770598411464357/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_15 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 3168463105667330922950249012674422361937564455933589345817882573299933567710571685119689510813249155425492430212385471209708142881157526351291115919076324300146015402815649852612496506350596599765465997516627636222056898380901085505530697519657094 (-1967101899945958925649/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_16 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 2889843300315074335236070387184841504667104191859439829110474137271126070178616578510468822726613407677825966261149325305532531464646206869191960925082385061945435160803903317007061938060612849656778900225240867928162233546333732499195912033071238 (-199650684942495762957/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_17 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 3053580171519489699515532792279160972965197074797223360326712160885605186953231564023983409633937335207029241784177377874587822982744524514957766145446080143605259650972717249936306084473569634393617203478046675934286121145057532162822303831453830 (-3970600133195320143/976562500000000000:ℚ) true)
private def leaf_adv320B1Span3p38_0_18 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 3233415088193033582138230032678157207967962341119330789165601889267914762265295807881866194167443677603327267314369299618332539910337591712534439607450899175595019837718096295324330061005475571758215012416693197774447887621090910471130205401346182 (-372414139136289693/100000000000000000:ℚ) true)

private def tree_adv320B1Span3p38_0 : ChartTree 81 10 :=
  .split 2 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv320B1Span3p38_0_0)
        (.split 2 false
          (.split 0 true
            (.leaf leaf_adv320B1Span3p38_0_1)
            (.leaf leaf_adv320B1Span3p38_0_2))
          (.leaf leaf_adv320B1Span3p38_0_3)))
      (.split 1 true
        (.split 2 false
          (.split 0 false
            (.leaf leaf_adv320B1Span3p38_0_4)
            (.split 0 true
              (.leaf leaf_adv320B1Span3p38_0_5)
              (.leaf leaf_adv320B1Span3p38_0_6)))
          (.split 0 false
            (.leaf leaf_adv320B1Span3p38_0_7)
            (.split 0 true
              (.split 2 true
                (.leaf leaf_adv320B1Span3p38_0_8)
                (.leaf leaf_adv320B1Span3p38_0_9))
              (.split 2 true
                (.split 1 true
                  (.split 2 false
                    (.leaf leaf_adv320B1Span3p38_0_10)
                    (.leaf leaf_adv320B1Span3p38_0_11))
                  (.leaf leaf_adv320B1Span3p38_0_12))
                (.leaf leaf_adv320B1Span3p38_0_13)))))
        (.split 2 false
          (.leaf leaf_adv320B1Span3p38_0_14)
          (.leaf leaf_adv320B1Span3p38_0_15))))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv320B1Span3p38_0_16)
        (.leaf leaf_adv320B1Span3p38_0_17))
      (.leaf leaf_adv320B1Span3p38_0_18))

private theorem support_adv320B1Span3p38_0 : ∀ j, ((model_adv320B1Span3p38_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p38_0_0_valid : leaf_adv320B1Span3p38_0_0.Valid model_adv320B1Span3p38_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p38_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_1_valid : leaf_adv320B1Span3p38_0_1.Valid model_adv320B1Span3p38_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true false) leaf_adv320B1Span3p38_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_2_valid : leaf_adv320B1Span3p38_0_2.Valid model_adv320B1Span3p38_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 0 true true) leaf_adv320B1Span3p38_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_3_valid : leaf_adv320B1Span3p38_0_3.Valid model_adv320B1Span3p38_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) leaf_adv320B1Span3p38_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_4_valid : leaf_adv320B1Span3p38_0_4.Valid model_adv320B1Span3p38_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 false false) leaf_adv320B1Span3p38_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_5_valid : leaf_adv320B1Span3p38_0_5.Valid model_adv320B1Span3p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p38_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_6_valid : leaf_adv320B1Span3p38_0_6.Valid model_adv320B1Span3p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true true) leaf_adv320B1Span3p38_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_7_valid : leaf_adv320B1Span3p38_0_7.Valid model_adv320B1Span3p38_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false false) leaf_adv320B1Span3p38_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_8_valid : leaf_adv320B1Span3p38_0_8.Valid model_adv320B1Span3p38_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 2 true false) leaf_adv320B1Span3p38_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_9_valid : leaf_adv320B1Span3p38_0_9.Valid model_adv320B1Span3p38_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span3p38_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_10_valid : leaf_adv320B1Span3p38_0_10.Valid model_adv320B1Span3p38_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv320B1Span3p38_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_11_valid : leaf_adv320B1Span3p38_0_11.Valid model_adv320B1Span3p38_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span3p38_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_12_valid : leaf_adv320B1Span3p38_0_12.Valid model_adv320B1Span3p38_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p38_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_13_valid : leaf_adv320B1Span3p38_0_13.Valid model_adv320B1Span3p38_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv320B1Span3p38_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_14_valid : leaf_adv320B1Span3p38_0_14.Valid model_adv320B1Span3p38_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false) leaf_adv320B1Span3p38_0_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_15_valid : leaf_adv320B1Span3p38_0_15.Valid model_adv320B1Span3p38_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true) leaf_adv320B1Span3p38_0_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_16_valid : leaf_adv320B1Span3p38_0_16.Valid model_adv320B1Span3p38_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span3p38_0_16 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_17_valid : leaf_adv320B1Span3p38_0_17.Valid model_adv320B1Span3p38_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p38_0_17 (by decide +kernel)
private theorem leaf_adv320B1Span3p38_0_18_valid : leaf_adv320B1Span3p38_0_18.Valid model_adv320B1Span3p38_0 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p38_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true true) leaf_adv320B1Span3p38_0_18 (by decide +kernel)

private theorem valid_adv320B1Span3p38_0 : tree_adv320B1Span3p38_0.Valid model_adv320B1Span3p38_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B1Span3p38_0_0_valid,⟨⟨leaf_adv320B1Span3p38_0_1_valid,leaf_adv320B1Span3p38_0_2_valid⟩,leaf_adv320B1Span3p38_0_3_valid⟩⟩,⟨⟨⟨leaf_adv320B1Span3p38_0_4_valid,⟨leaf_adv320B1Span3p38_0_5_valid,leaf_adv320B1Span3p38_0_6_valid⟩⟩,⟨leaf_adv320B1Span3p38_0_7_valid,⟨⟨leaf_adv320B1Span3p38_0_8_valid,leaf_adv320B1Span3p38_0_9_valid⟩,⟨⟨⟨leaf_adv320B1Span3p38_0_10_valid,leaf_adv320B1Span3p38_0_11_valid⟩,leaf_adv320B1Span3p38_0_12_valid⟩,leaf_adv320B1Span3p38_0_13_valid⟩⟩⟩⟩,⟨leaf_adv320B1Span3p38_0_14_valid,leaf_adv320B1Span3p38_0_15_valid⟩⟩⟩,⟨⟨leaf_adv320B1Span3p38_0_16_valid,leaf_adv320B1Span3p38_0_17_valid⟩,leaf_adv320B1Span3p38_0_18_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p38_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p38_0.orders model_adv320B1Span3p38_0.signs := by
    simpa only [model_adv320B1Span3p38_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p38_0.orders model_adv320B1Span3p38_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p38_0.orders model_adv320B1Span3p38_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p38_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p38_0_0_valid
    · exact cap_adv320B1Span3p38_0_1_valid
    · exact cap_adv320B1Span3p38_0_2_valid
    · exact cap_adv320B1Span3p38_0_3_valid
    · exact cap_adv320B1Span3p38_0_4_valid
    · exact cap_adv320B1Span3p38_0_5_valid
    · exact cap_adv320B1Span3p38_0_6_valid
    · exact cap_adv320B1Span3p38_0_7_valid
    · exact cap_adv320B1Span3p38_0_8_valid
    · exact cap_adv320B1Span3p38_0_9_valid
  have hExtra : model_adv320B1Span3p38_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p38_0.extra.bound := by
    simp only [model_adv320B1Span3p38_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p38_0.signs i (model_adv320B1Span3p38_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p38_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p38_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p38_0 valid_adv320B1Span3p38_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,true,true]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p38_0 p ha hb X h

#print axioms solution
